#!/usr/bin/env python3
"""Verify exported project modules; default to a full fresh source rebuild.

--incremental may reuse a module only when its source and compiled-file hashes
match an earlier successful record and none of its project dependencies changed.
The final axiom audit always runs. The empty-kernel replay is a separate script.
"""
from __future__ import annotations
import argparse,hashlib,json,os,pathlib,re,shutil,subprocess,sys,time
ROOT=pathlib.Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--incremental',action='store_true',
                    help='reuse only hash-verified successful project artifacts')
args=parser.parse_args()
LEAN=pathlib.Path(os.environ.get('LEAN_BIN') or shutil.which('lean') or '')
if not LEAN.is_file():
    raise SystemExit('Lean not found; activate the pinned toolchain or set LEAN_BIN.')
BUILD=ROOT/'.lake/verification/lib/lean'
LOGS=ROOT/'verification/build'
MODULE_TIMEOUT=float(os.environ.get('LEAN_MODULE_TIMEOUT','300'))
version=subprocess.check_output([str(LEAN),'--version'],text=True).strip()
manifest_sha=hashlib.sha256((ROOT/'lake-manifest.json').read_bytes()).hexdigest()
axiom_spec_sha=hashlib.sha256((ROOT/'verification/Axioms.lean').read_bytes()).hexdigest()
report=ROOT/'verification/build-results.json'
previous={}
if args.incremental and report.is_file():
    cached=json.loads(report.read_text())
    if isinstance(cached,dict) and cached.get('lean')==version and \
            cached.get('dependency_manifest_sha256')==manifest_sha:
        previous={r['module']:r for r in cached.get('modules',[])}
if not args.incremental and BUILD.exists():
    shutil.rmtree(BUILD)
BUILD.mkdir(parents=True,exist_ok=True)
LOGS.mkdir(parents=True,exist_ok=True)
packages=sorted((ROOT/'.lake/packages').glob('*/.lake/build/lib/lean'))
if not packages:
    raise SystemExit('No dependency artifacts found; run lake exe cache get first.')
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(map(str,[BUILD,*packages]))
env['PATH']=str(LEAN.parent)+os.pathsep+env.get('PATH','')
seen=set(); ordered=[]; dependencies={}
def visit(module):
    if module in seen:return
    seen.add(module)
    path=ROOT.joinpath(*module.split('.')).with_suffix('.lean')
    if not path.exists():raise SystemExit(f'Missing project module: {module}')
    deps=[]
    for line in path.read_text().splitlines():
        if line.startswith('import '):
            for name in line[7:].split():
                if name.startswith('SingletonTransfer'):
                    deps.append(name)
                    visit(name)
    dependencies[module]=deps
    ordered.append((module,path))
visit('SingletonTransfer')
results=[]; rebuilt=set()
def write_report(audit_passed=False):
    report.write_text(json.dumps({
        'lean':version,'dependency_manifest_sha256':manifest_sha,
        'axiom_spec_sha256':axiom_spec_sha,
        'verification_mode':'hash-checked incremental' if args.incremental else 'fresh source rebuild',
        'modules':results,'axiom_audit_passed':audit_passed,
        'allowed_axioms':['Classical.choice','Quot.sound','propext'],
        'compiled_this_run':sum(not r.get('reused',False) for r in results),
        'reused_verified_modules':sum(r.get('reused',False) for r in results)
    },indent=2)+'\n')
for module,path in ordered:
    out=BUILD.joinpath(*module.split('.')).with_suffix('.olean')
    out.parent.mkdir(parents=True,exist_ok=True)
    source_sha=hashlib.sha256(path.read_bytes()).hexdigest()
    old=previous.get(module,{})
    reusable=(args.incremental and old.get('returncode')==0 and
              old.get('warnings')==0 and old.get('source_sha256')==source_sha and
              out.is_file() and old.get('olean_sha256')==hashlib.sha256(out.read_bytes()).hexdigest()
              and not any(d in rebuilt for d in dependencies[module]))
    if reusable:
        result={**old,'seconds':0.0,'reused':True,
                'original_compile_seconds':old.get('original_compile_seconds',old['seconds'])}
        results.append(result)
        print('Reusing verified '+module,flush=True)
        write_report()
        continue
    rebuilt.add(module)
    if out.exists():out.unlink()
    start=time.monotonic()
    print('Compiling '+module,flush=True)
    try:
        p=subprocess.run([str(LEAN),'-j1','-o',str(out),str(path.relative_to(ROOT))],
                         cwd=ROOT,env=env,text=True,capture_output=True,timeout=MODULE_TIMEOUT)
    except subprocess.TimeoutExpired as exc:
        def as_text(value):
            return value.decode(errors='replace') if isinstance(value,bytes) else (value or '')
        log=as_text(exc.stdout)+as_text(exc.stderr)+f'\nCompiler exceeded {MODULE_TIMEOUT:g} seconds.\n'
        (LOGS/(module+'.log')).write_text(log)
        results.append({'module':module,'returncode':124,
                        'seconds':round(time.monotonic()-start,3),
                        'source_sha256':source_sha,'reused':False,
                        'warnings':len(re.findall(r'\bwarning:',log))})
        write_report()
        print(log,flush=True)
        raise SystemExit(124)
    log=p.stdout+p.stderr
    (LOGS/(module+'.log')).write_text(log)
    result={'module':module,'returncode':p.returncode,
            'seconds':round(time.monotonic()-start,3),
            'source_sha256':source_sha,'reused':False,
            'warnings':len(re.findall(r'\bwarning:',log))}
    if hashlib.sha256(path.read_bytes()).hexdigest()!=source_sha:
        raise SystemExit('Source changed during compilation: '+module)
    if p.returncode==0:
        result['olean_sha256']=hashlib.sha256(out.read_bytes()).hexdigest()
    results.append(result)
    write_report()
    print(json.dumps(result),flush=True)
    if p.returncode:
        print(log,flush=True)
        raise SystemExit(p.returncode)
p=subprocess.run([str(LEAN),'-j1','verification/Axioms.lean'],cwd=ROOT,env=env,
                 text=True,capture_output=True)
(ROOT/'verification/axioms.log').write_text(p.stdout+p.stderr)
if p.returncode:
    print(p.stdout+p.stderr,flush=True);raise SystemExit(p.returncode)
allowed={'propext','Classical.choice','Quot.sound'}
for group in re.findall(r'depends on axioms:\s*\[([^]]*)\]',p.stdout):
    used={a.strip() for a in group.split(',') if a.strip()}
    if not used <= allowed:
        raise SystemExit('Unexpected axioms: '+', '.join(sorted(used-allowed)))
if hashlib.sha256((ROOT/'verification/Axioms.lean').read_bytes()).hexdigest()!=axiom_spec_sha:
    raise SystemExit('Axiom audit targets changed during verification.')
write_report(audit_passed=True)
print('Project source verification and axiom audit passed.',flush=True)
