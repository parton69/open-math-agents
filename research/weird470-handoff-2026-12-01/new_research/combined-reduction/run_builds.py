#!/usr/bin/env python3
"""Check isolated natural interfaces, then optionally the exact catalogue wrapper."""
import argparse,hashlib,json,os,shutil,subprocess,time
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--catalogue',action='store_true')
parser.add_argument('--only',nargs='+')
parser.add_argument('--threads',type=int,default=1)
args=parser.parse_args()
task=Path(__file__).resolve().parent
root=task.parents[1]
binary=root/'lean-validation/toolchain/lean-4.33.1-linux/bin/lean'
build=task/'build';build.mkdir(exist_ok=True)
env=os.environ.copy()
env['LEAN_PATH']=':'.join([str(build),str(task.parent/'variable_c/build'),
    str(task.parent/'below_cube/build'),(root/'lean-validation/lean-path.txt').read_text().strip()])
mods=['BelowCubeArithmetic','CombinedAudit']
if args.catalogue:
    mods += ['OMAReductions.R_Erdos470_erdos_470_parts_ii_R3',
             'OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2','CombinedBindings']
if args.only: mods=args.only
report_file=task/'build-report.json'
records=json.loads(report_file.read_text()) if report_file.exists() else []
for mod in mods:
    if mod=='OMAReductions.R_Erdos470_erdos_470_parts_ii_R3':
        source=root/'lean-validation/open-math-agents/reductions/Erdos470.erdos_470.parts.ii.R3.lean'
    elif mod=='OMAReductions.R_Erdos470_erdos_470_parts_ii_R3_H2_R2':
        source=task/'Erdos470.erdos_470.parts.ii.R3.H2.R2.lean'
    else:
        source=task/(mod+'.lean')
    dest=build/Path(*mod.split('.')).with_suffix('.lean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(source,dest)
    snapshot=dest.read_bytes()
    cmd=[str(binary),f'-j{args.threads}','-M4500','-DautoImplicit=false',
         '-DrelaxedAutoImplicit=false','-o',str(dest.with_suffix('.olean')),str(dest)]
    start=time.monotonic()
    log=task/(mod.replace('.','_')+'.build.log')
    with log.open('w') as stream:
        code=subprocess.run(cmd,cwd=build,env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
    record=dict(module=mod,source_sha256=hashlib.sha256(snapshot).hexdigest(),
                source_bytes=len(snapshot),exit_code=code,elapsed_seconds=time.monotonic()-start,command=cmd)
    records.append(record)
    report_file.write_text(json.dumps(records,indent=2)+'\n')
    print(json.dumps(record),flush=True)
    if code:
        print(log.read_text(),flush=True)
        raise SystemExit(code)
