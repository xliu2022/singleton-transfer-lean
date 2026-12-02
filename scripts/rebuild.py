#!/usr/bin/env python3
"""Compile the proof library in dependency order and audit its public declarations."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from module_artifacts import SUFFIXES, artifact_hashes, artifacts_match, digest

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / '.lake/verification/lib/lean'
LOGS = ROOT / 'verification/build'
REPORT = ROOT / 'verification/build-results.json'
AXIOMS = ROOT / 'verification/Axioms.lean'
ALLOWED = {'Classical.choice', 'Quot.sound', 'propext'}
IMPORT = re.compile(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(SingletonTransfer(?:\.\w+)*)\s*$', re.M)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--incremental', action='store_true',
                        help='reuse complete hash-verified modules with unchanged dependencies')
    parser.add_argument('-j', '--jobs', type=int, default=1,
                        help='maximum number of independent modules compiled concurrently')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    lean = os.environ.get('LEAN_BIN') or shutil.which('lean')
    if not lean or not Path(lean).is_file():
        raise SystemExit('Activate the pinned toolchain or set LEAN_BIN.')
    packages = sorted((ROOT / '.lake/packages').glob('*/.lake/build/lib/lean'))
    if not packages:
        raise SystemExit('No dependency artifacts found; run lake exe cache get first.')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    manifest = ROOT / 'lake-manifest.json'
    manifest_sha, axiom_sha = digest(manifest), digest(AXIOMS)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [BUILD, *packages])),
               PATH=str(Path(lean).parent) + os.pathsep + os.environ.get('PATH', ''))
    timeout = float(os.environ.get('LEAN_MODULE_TIMEOUT', '300'))

    sources = {'.'.join(path.relative_to(ROOT).with_suffix('').parts): path
               for path in [ROOT / 'SingletonTransfer.lean', *sorted((ROOT / 'SingletonTransfer').rglob('*.lean'))]}
    deps = {name: set(IMPORT.findall(path.read_text())) for name, path in sources.items()}
    order = list(TopologicalSorter(deps).static_order())
    if set(order) != set(sources):
        raise SystemExit('A project import has no corresponding source file.')
    reached, todo = set(), ['SingletonTransfer']
    while todo:
        name = todo.pop()
        if name not in reached:
            reached.add(name)
            todo.extend(deps[name])
    if reached != set(sources):
        raise SystemExit('Modules missing from the umbrella: ' + ', '.join(sorted(set(sources) - reached)))
    old = {}
    if args.incremental and REPORT.is_file():
        previous = json.loads(REPORT.read_text())
        if previous.get('lean') == version and previous.get('dependency_manifest_sha256') == manifest_sha:
            old = {row['module']: row for row in previous['modules']}
    if not args.incremental and BUILD.exists():
        shutil.rmtree(BUILD)
    BUILD.mkdir(parents=True, exist_ok=True)
    LOGS.mkdir(parents=True, exist_ok=True)
    results = {}

    def record(audited=False):
        rows = [results[name] for name in order if name in results]
        report = {
            'lean': version, 'dependency_manifest_sha256': manifest_sha, 'axiom_spec_sha256': axiom_sha,
            'verification_mode': 'hash-checked incremental' if args.incremental else 'fresh source rebuild',
            'modules': rows, 'axiom_audit_passed': audited, 'allowed_axioms': sorted(ALLOWED),
            'compiled_this_run': sum(not row['reused'] for row in rows),
            'reused_verified_modules': sum(row['reused'] for row in rows),
        }
        temporary = REPORT.with_suffix('.json.tmp')
        temporary.write_text(json.dumps(report, indent=2) + '\n')
        temporary.replace(REPORT)

    def compile_module(name, dependencies_reused):
        source = sources[name]
        output = BUILD.joinpath(*name.split('.')).with_suffix('.olean')
        output.parent.mkdir(parents=True, exist_ok=True)
        source_sha = digest(source)
        prior = old.get(name, {})
        if (dependencies_reused and prior.get('returncode') == 0 and prior.get('warnings') == 0
                and prior.get('source_sha256') == source_sha and artifacts_match(prior, output)):
            return {**prior, 'reused': True, 'seconds': 0.0,
                    'original_compile_seconds': prior.get('original_compile_seconds', prior['seconds'])}
        # A failed compiler must never inherit an artifact from a previous attempt.
        for suffix in SUFFIXES:
            output.with_suffix(suffix).unlink(missing_ok=True)
        start = time.monotonic()
        try:
            proc = subprocess.run([lean, '-j1', '-o', str(output), str(source.relative_to(ROOT))],
                                  cwd=ROOT, env=env, text=True, capture_output=True, timeout=timeout)
            log, code = proc.stdout + proc.stderr, proc.returncode
        except subprocess.TimeoutExpired as exc:
            def decoded(data):
                return data.decode(errors='replace') if isinstance(data, bytes) else (data or '')
            log = decoded(exc.stdout) + decoded(exc.stderr) + f'\nCompiler exceeded {timeout:g} seconds.\n'
            code = 124
        warnings = len(re.findall(r'\bwarning:', log))
        row = {'module': name, 'returncode': code, 'warnings': warnings, 'reused': False,
               'seconds': round(time.monotonic() - start, 3), 'source_sha256': source_sha}
        if not code:
            hashes = artifact_hashes(output)
            if hashes is None or digest(source) != source_sha:
                log += '\nMissing module artifacts or source changed during compilation.\n'
                row['returncode'] = 1
            else:
                row.update(artifact_sha256=hashes, olean_sha256=hashes['.olean'])
        (LOGS / (name + '.log')).write_text(log)
        return row

    # Only schedule a module after all its imports have completed successfully.
    sorter = TopologicalSorter(deps)
    sorter.prepare()
    futures, ready = {}, []
    record()
    try:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while sorter.is_active():
                ready.extend(sorter.get_ready())
                while ready and len(futures) < args.jobs:
                    name = ready.pop()
                    unchanged = all(results[d]['reused'] for d in deps[name])
                    futures[pool.submit(compile_module, name, unchanged)] = name
                finished, _ = wait(futures, return_when=FIRST_COMPLETED)
                for future in finished:
                    name = futures.pop(future)
                    row = results[name] = future.result()
                    if row['returncode'] or row['warnings']:
                        print((LOGS / (name + '.log')).read_text(), flush=True)
                        raise SystemExit(row['returncode'] or 1)
                    sorter.done(name)
                    if len(results) % 50 == 0 or name == 'SingletonTransfer':
                        print(f'{len(results)}/{len(sources)} verified through {name}', flush=True)
                        record()
    finally:
        record()
    audit = subprocess.run([lean, '-j1', str(AXIOMS)], cwd=ROOT, env=env, capture_output=True, text=True)
    (ROOT / 'verification/axioms.log').write_text(audit.stdout + audit.stderr)
    names = re.findall(r'^#print axioms (\S+)', AXIOMS.read_text(), re.M)
    lines = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",
                       audit.stdout)
    if (audit.returncode or 'warning:' in audit.stdout + audit.stderr
            or sorted(name for name, _ in lines) != sorted(names)):
        raise SystemExit('Incomplete axiom audit; see verification/axioms.log.')
    for name, group in lines:
        used = {value.strip() for value in group.split(',') if value.strip()}
        if not used <= ALLOWED:
            raise SystemExit(f'{name} uses unexpected axioms: {sorted(used - ALLOWED)}')
    if digest(AXIOMS) != axiom_sha or digest(manifest) != manifest_sha:
        raise SystemExit('Verification inputs changed during the build.')
    record(audited=True)
    print('Project source verification and axiom audit passed.', flush=True)


if __name__ == '__main__':
    main()
