#!/usr/bin/env python3
"""Package portable source, pinned dependencies, and verification records."""
import argparse,hashlib,json,pathlib,tempfile,zipfile
from module_artifacts import artifacts_match
root=pathlib.Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser()
parser.add_argument('--output',type=pathlib.Path,default=root/'singleton_transfer_lean.zip')
parser.add_argument('--include-verified-cache',action='store_true',
                    help='retain hash-verified project artifacts for later incremental continuation')
args=parser.parse_args()
files=[root/x for x in ['README.md','LICENSE','SingletonTransfer.lean','Challenge.lean','Solution.lean',
                         'comparator.json','formalization.yaml','StructureChallenge.lean','StructureSolution.lean',
                         'structure-comparator.json','palomar/structure/formalization.yaml','lakefile.toml','lake-manifest.json',
                         'lean-toolchain','.gitignore']]
tex_auxiliary_suffixes = ('.aux', '.fdb_latexmk', '.fls', '.log', '.out', '.synctex.gz')
files += [p for base in ['SingletonTransfer','docs','verification','.github/workflows'] for p in (root/base).rglob('*')
          if p.is_file() and p.name != '.DS_Store' and '__pycache__' not in p.parts
          and not (base == 'docs' and p.name.endswith(tex_auxiliary_suffixes))]
files += [root/'scripts'/x for x in ['rebuild.py','replay.py','package.py','module_artifacts.py']]
cache_count=0
checked_hashes={}
if args.include_verified_cache:
    build_path=root/'verification/build-results.json'
    def read_checked_json(path):
        data=path.read_bytes()
        checked_hashes[path]=hashlib.sha256(data).hexdigest()
        return json.loads(data)
    build=read_checked_json(build_path)
    replay=read_checked_json(root/'verification/kernel-replay.json')
    def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
    if not build.get('axiom_audit_passed') or replay.get('status')!='passed' or \
            replay.get('verified_build_report_sha256')!=checked_hashes[build_path]:
        raise SystemExit('A successful matching build and empty-kernel replay are required for cache packaging.')
    if build.get('dependency_manifest_sha256')!=digest(root/'lake-manifest.json') or \
            build.get('axiom_spec_sha256')!=digest(root/'verification/Axioms.lean'):
        raise SystemExit('Verification inputs changed after the successful build.')
    checked_hashes[root/'lake-manifest.json']=build['dependency_manifest_sha256']
    checked_hashes[root/'verification/Axioms.lean']=build['axiom_spec_sha256']
    for row in build['modules']:
        source=root.joinpath(*row['module'].split('.')).with_suffix('.lean')
        compiled=(root/'.lake/verification/lib/lean').joinpath(*row['module'].split('.')).with_suffix('.olean')
        if row.get('returncode')!=0 or row.get('warnings')!=0 or \
                digest(source)!=row.get('source_sha256') or \
                not artifacts_match(row,compiled):
            raise SystemExit('Unverified project cache entry: '+row['module'])
        for suffix,expected_sha in row['artifact_sha256'].items():
            part=compiled.with_suffix(suffix)
            files.append(part)
            checked_hashes[part]=expected_sha
        checked_hashes[source]=row['source_sha256']
        cache_count+=1
files=sorted(set(files),key=lambda p:str(p.relative_to(root)))
args.output.parent.mkdir(parents=True,exist_ok=True)
with tempfile.NamedTemporaryFile(prefix=args.output.name+'.',suffix='.tmp',
                                 dir=args.output.parent,delete=False) as temporary:
    temporary_path=pathlib.Path(temporary.name)
try:
    with zipfile.ZipFile(temporary_path,'w',zipfile.ZIP_DEFLATED) as z:
        for f in files:
            data=f.read_bytes()
            if f in checked_hashes and hashlib.sha256(data).hexdigest()!=checked_hashes[f]:
                raise SystemExit('Verified file changed during packaging: '+str(f.relative_to(root)))
            z.writestr(str(pathlib.Path('singleton_transfer_lean')/f.relative_to(root)),data)
    temporary_path.replace(args.output)
finally:
    temporary_path.unlink(missing_ok=True)
print(json.dumps({'file':str(args.output.resolve()),'bytes':args.output.stat().st_size,
                  'sha256':hashlib.sha256(args.output.read_bytes()).hexdigest(),'entries':len(files),
                  'verified_project_artifacts':cache_count},indent=2))
