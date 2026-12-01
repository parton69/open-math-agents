#!/usr/bin/env python3
"""Compile an isolated copy using the existing pinned Mathlib cache."""
import argparse,hashlib,json,os,shutil,subprocess,time
from pathlib import Path
TASK=Path(__file__).resolve().parent
BASE=TASK.parents[1]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal-conjectures',type=Path,default=BASE/'lean-validation/formal-conjectures')
parser.add_argument('--lean-bin',type=Path,default=BASE/'lean-validation/toolchain/lean-4.33.1-linux/bin')
parser.add_argument('--baseline',type=Path,default=BASE/'restored/weird470-integration/research/weird470-refinements/lean')
parser.add_argument('--build-dir',type=Path,default=TASK/'build')
parser.add_argument('--only',nargs='+',help='Compile only the selected module names')
args=parser.parse_args()
FC=args.formal_conjectures.resolve();BIN=args.lean_bin.resolve()
OLD=args.baseline.resolve();BUILD=args.build_dir.resolve()
BUILD.mkdir(exist_ok=True)
env=os.environ.copy()
lakepath=subprocess.check_output([str(BIN/'lake'),'env','printenv','LEAN_PATH'],cwd=FC,text=True).strip()
env['LEAN_PATH']=str(BUILD)+':'+lakepath
mods=['IannucciBound','GeneralAbundance','Construction','DyadicFamily','DyadicGeneral',
      'VariableCArithmetic','VariableCPrimes','VariableCPolynomials','AuditVariableC']
if args.only:
    mods=args.only
report_path=TASK/'build-report.json'
report=json.loads(report_path.read_text()) if report_path.exists() else []
for mod in mods:
    source=(TASK if (TASK/(mod+'.lean')).exists() else OLD)/(mod+'.lean')
    dest=BUILD/source.name
    shutil.copyfile(source,dest)
    snapshot=dest.read_bytes()
    cmd=[str(BIN/'lean'),'-j1','-M4500','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
         '-o',str(BUILD/(mod+'.olean')),str(dest)]
    start=time.monotonic()
    with (TASK/(mod+'.build.log')).open('w') as log:
        proc=subprocess.run(cmd,cwd=BUILD,env=env,stdout=log,stderr=subprocess.STDOUT)
    row={'module':mod,'source_sha256':hashlib.sha256(snapshot).hexdigest(),
         'source_bytes':len(snapshot),'exit_code':proc.returncode,
         'elapsed_seconds':time.monotonic()-start,'command':cmd}
    report.append(row)
    (TASK/'build-report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(row),flush=True)
    if proc.returncode:
        print((TASK/(mod+'.build.log')).read_text(),flush=True)
        raise SystemExit(proc.returncode)
