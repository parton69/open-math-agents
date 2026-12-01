#!/usr/bin/env python3
"""Recheck every proof module serially in a supplied pinned Lake environment."""
from pathlib import Path
import argparse,json,os,subprocess,sys,time

HERE=Path(__file__).resolve().parent
PACKAGE=HERE.parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--environment',type=Path,required=True,help='Lake project with the pinned Mathlib dependency installed')
parser.add_argument('--lake',default='lake',help='Lake executable, optionally an absolute path')
parser.add_argument('--build',type=Path,default=HERE/'build',help='Directory for generated olean files')
args=parser.parse_args()
project=args.environment.resolve();build=args.build.resolve()
def lake_output(*cmd):
 return subprocess.check_output([args.lake,'env',*cmd],cwd=project,text=True).strip()
prefix=Path(lake_output('lean','--print-prefix'))
lean=prefix/'bin/lean'
version=subprocess.check_output([str(lean),'-V'],text=True).strip()
if version!='4.33.1':raise RuntimeError('Expected Lean4.33.1, got '+version)
mathlib=project/'.lake/packages/mathlib'
if mathlib.exists():
 revision=subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
 if revision!='0df444a360eaa60ab8c11dca51a86af692955474':
  raise RuntimeError('Mathlib revision differs from the verified pin: '+revision)
environment=dict(os.environ)
environment['LEAN_PATH']=str(build)+':'+lake_output('printenv','LEAN_PATH')
order=json.loads((HERE/'build_order.json').read_text())
statuses=[]
logs=HERE/'recheck_logs';logs.mkdir(exist_ok=True)
def check(name,source,root,output=None):
 cmd=[str(lean),'-R',str(root),'-j1','-M3000','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
 if output is not None:
  output.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(output)]
 cmd.append(str(source));start=time.monotonic()
 result=subprocess.run(cmd,cwd=project,env=environment,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1800)
 status={'module':name,'exit_code':result.returncode,'seconds':time.monotonic()-start}
 (logs/(name+'.log')).write_text(result.stdout)
 statuses.append(status);(logs/'status.json').write_text(json.dumps(statuses,indent=2)+'\n')
 print(json.dumps(status),flush=True)
 if result.returncode:
  print(result.stdout);raise SystemExit(result.returncode)
for name in order:
 rel=Path(*name.split('.'))
 check(name,PACKAGE/'lean'/rel.with_suffix('.lean'),PACKAGE/'lean',build/rel.with_suffix('.olean'))
for name in ['AxiomAudit','StatementGuard']:
 check(name,HERE/(name+'.lean'),HERE)
print('All proof modules, axiom checks and exact statement guards passed.',flush=True)
