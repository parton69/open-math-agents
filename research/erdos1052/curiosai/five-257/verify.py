#!/usr/bin/env python3
"""Replay every certificate in a pinned Left to Solve Lean project."""
from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib,json,os,subprocess,sys
from pathlib import Path
p=ArgumentParser()
p.add_argument('--lake-project',type=Path,required=True,help='pinned formal-conjectures Lake project with the two registered reductions built')
p.add_argument('--output',type=Path,required=True,help='directory for isolated object files and compilation logs')
p.add_argument('--jobs',type=int,default=2)
args=p.parse_args()
if not 1<=args.jobs<=32:p.error('--jobs must lie between 1 and 32')
src=Path(__file__).resolve().parent;out=args.output.resolve();out.mkdir(parents=True,exist_ok=True)
if out==src:p.error('choose an output directory other than the source directory')
prj=args.lake_project.resolve();manifest=json.loads((src/'manifest.json').read_text())
mods={m['name']:m for m in manifest['modules']}
for name,m in mods.items():
 if hashlib.sha256((src/(name+'.lean')).read_bytes()).hexdigest()!=m['sha256']:
  sys.exit(f'Unexpected source digest for {name}')
path_env=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=prj,text=True).strip()
exe=subprocess.check_output(['lake','env','which','lean'],cwd=prj,text=True).strip()
lean_version=subprocess.check_output([exe,'--version'],text=True).strip()
print(lean_version,flush=True)
if 'version 4.33.1,' not in lean_version:sys.exit('Expected the event toolchain, Lean 4.33.1')
env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+path_env)
def build(name):
 target=out/(name+'.olean')
 with (out/(name+'.log')).open('w') as log:
  r=subprocess.run([exe,'-j','1','-M','14000','-R',str(src),'-o',str(target),str(src/(name+'.lean'))],cwd=prj,env=env,stdout=log,stderr=subprocess.STDOUT)
 return r.returncode
pending=set(mods);running={};done=set()
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
 while pending or running:
  for name in sorted(tuple(pending)):
   if len(running)>=args.jobs:break
   if all(v not in mods or v in done for v in mods[name]['imports']):
    pending.remove(name);running[pool.submit(build,name)]=name
  if not running:sys.exit('The manifest contains cyclic dependencies')
  ready,_=wait(running,return_when=FIRST_COMPLETED)
  for f in ready:
   name=running.pop(f)
   if f.result():
    sys.exit(f'{name} failed; see {out/(name+".log")}')
   done.add(name);print(f'{len(done)}/{len(mods)} {name}',flush=True)
for name in manifest['entry_points']:
 log=(out/(name+'.log')).read_text()
 for ln in log.splitlines():
  if 'depends on axioms:' in ln:print(ln)
 if 'sorryAx' in log:sys.exit('Unresolved proof at '+name)
print('All source modules replayed successfully.')
