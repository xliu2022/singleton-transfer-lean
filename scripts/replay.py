#!/usr/bin/env python3
"""Check source freshness, export principal proof closures, and recheck from empty."""
import hashlib,json,os,pathlib,re,shutil,subprocess,time
from module_artifacts import artifacts_match

root=pathlib.Path(__file__).resolve().parents[1]
report=root/'verification/kernel-replay.json'
log_path=root/'verification/kernel-replay.log'
build_path=root/'verification/build-results.json'
axioms_path=root/'verification/Axioms.lean'
targets=re.findall(r'^#print axioms (\S+)',axioms_path.read_text(),re.M)
start=time.monotonic()
result={'status':'incomplete','returncode':None,'targets':targets,
        'scope':'principal theorem statements and proofs, with their full transitive dependency closure',
        'checker':'Lean kernel replay from an empty environment; quotient declarations post-checked'}
report.write_text(json.dumps(result,indent=2)+'\n')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def stop(stage,message,code=1):
    result.update(status=stage,returncode=code,seconds=round(time.monotonic()-start,3))
    report.write_text(json.dumps(result,indent=2)+'\n')
    log_path.write_text(message+'\n')
    print(message,flush=True)
    raise SystemExit(code)

if not build_path.is_file():
    stop('preflight_failed','Build record missing; run scripts/rebuild.py first.')
build_digest=digest(build_path)
build=json.loads(build_path.read_text())

def check_freshness():
    if digest(build_path)!=build_digest:
        stop('preflight_failed','Build record changed during replay.')
    if not build.get('axiom_audit_passed'):
        stop('preflight_failed','Successful source verification and axiom audit required.')
    if digest(root/'lake-manifest.json')!=build.get('dependency_manifest_sha256'):
        stop('preflight_failed','Dependency manifest differs from the verified build.')
    if digest(axioms_path)!=build.get('axiom_spec_sha256'):
        stop('preflight_failed','Axiom audit targets differ from the verified build.')
    rows=build.get('modules',[])
    if not rows or rows[-1].get('module')!='SingletonTransfer':
        stop('preflight_failed','Complete umbrella-module verification record required.')
    for row in rows:
        module=row['module']
        source=root.joinpath(*module.split('.')).with_suffix('.lean')
        compiled=(root/'.lake/verification/lib/lean').joinpath(*module.split('.')).with_suffix('.olean')
        if row.get('returncode')!=0 or row.get('warnings')!=0:
            stop('preflight_failed','Module was not verified without warnings: '+module)
        if not source.is_file() or digest(source)!=row.get('source_sha256'):
            stop('preflight_failed','Source differs from the verified build: '+module)
        if not artifacts_match(row,compiled):
            stop('preflight_failed','Compiled artifact differs from the verified build: '+module)

check_freshness()
result.update(source_freshness_checked=True,verified_modules=len(build['modules']),
              verified_build_report_sha256=build_digest)
checker=os.environ.get('LEAN_CHECKER') or shutil.which('leanchecker')
exporter=os.environ.get('LEAN_EXPORTER') or shutil.which('leanexport')
if not checker or not exporter:
    stop('tools_missing','leanchecker/leanexport not found; activate the pinned toolchain or set LEAN_CHECKER/LEAN_EXPORTER.')
paths=[root/'.lake/verification/lib/lean',*sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join(map(str,paths))
env['PATH']=str(pathlib.Path(checker).parent)+os.pathsep+env.get('PATH','')
export_path=root/'.lake/verification/principal-theorems.export'
result.update(export_command='leanexport SingletonTransfer -- <the targets listed below>',
              check_command='leanchecker --from-export principal-theorems.export')
with export_path.open('w') as f:
    p=subprocess.run([exporter,'SingletonTransfer','--',*targets],cwd=root,env=env,text=True,stdout=f,stderr=subprocess.PIPE)
if p.returncode:
    stop('export_failed',p.stderr,p.returncode)
print('Exported principal theorem dependency closure.',flush=True)
p=subprocess.run([checker,'--from-export',str(export_path)],cwd=root,env=env,text=True,capture_output=True)
if p.returncode:
    stop('kernel_failed',p.stdout+p.stderr,p.returncode)
check_freshness()
log_path.write_text(p.stdout+p.stderr)
result.update(status='passed',returncode=0,seconds=round(time.monotonic()-start,3),
              export_bytes=export_path.stat().st_size)
report.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True)
