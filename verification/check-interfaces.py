#!/usr/bin/env python3
"""Check all public statements and finite-construction computability metadata."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

root = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'scripts'))
from module_artifacts import artifacts_match
lean = Path(os.environ.get('LEAN_BIN') or shutil.which('lean') or '')
if not lean.is_file():
    raise SystemExit('Activate the pinned Lean toolchain or set LEAN_BIN.')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

build_path = root/'verification/build-results.json'
build_sha = digest(build_path)
build = json.loads(build_path.read_text())
if not build.get('axiom_audit_passed'):
    raise SystemExit('A successful complete source build is required.')
for row in build['modules']:
    source = root.joinpath(*row['module'].split('.')).with_suffix('.lean')
    compiled = (root/'.lake/verification/lib/lean').joinpath(*row['module'].split('.')).with_suffix('.olean')
    if row['returncode'] or row['warnings'] or digest(source) != row['source_sha256'] or not artifacts_match(row, compiled):
        raise SystemExit('Source or artifact differs from verified build: '+row['module'])

env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join(str(p) for p in [
    root/'.lake/verification/lib/lean',
    *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))])
env['PATH'] = str(lean.parent)+os.pathsep+env.get('PATH','')

for source_name, report_name, log_name, kind in [
    ('verification/Statements.lean','verification/phase46-statement-audit.json',
        'verification/phase46-statements.log','public statements'),
    ('verification/Phase46Computability.lean','verification/phase46-computability-audit.json',
        'verification/phase46-computability.log','finite construction computability')]:
    source = root/source_name
    source_sha = digest(source)
    start = time.monotonic()
    result = subprocess.run([str(lean),'-j1',source_name],cwd=root,env=env,
        text=True,capture_output=True)
    log = result.stdout+result.stderr
    (root/log_name).write_text(log)
    warnings = len(re.findall(r'\bwarning:',log))
    queries = len(re.findall(r'^#check ',source.read_text(),re.M)) if kind=='public statements' else len(re.findall(r'``SingletonTransfer\.',source.read_text()))
    successful_computability_checks = len(re.findall(r'^computable: ',log,re.M))
    passed = result.returncode == 0 and warnings == 0 and digest(source) == source_sha and digest(build_path) == build_sha
    if kind!='public statements':
        passed = passed and successful_computability_checks == queries
    report = {'phase':46,'kind':kind,'status':'passed' if passed else 'failed',
        'returncode':result.returncode,'warnings':warnings,'queries':queries,
        'seconds':round(time.monotonic()-start,3),'source':source_name,
        'source_sha256':source_sha,'verified_build_report_sha256':build_sha,'log':log_name}
    if kind!='public statements':
        report['successful_computability_checks'] = successful_computability_checks
    (root/report_name).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)
    if not passed:
        print(log,flush=True)
        raise SystemExit(result.returncode or 1)
