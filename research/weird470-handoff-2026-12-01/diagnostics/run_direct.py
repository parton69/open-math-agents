import datetime,json,os,pathlib,resource,signal,subprocess,sys,time
label,timeout_s,filename,*flags=sys.argv[1:]
root=pathlib.Path(__file__).resolve().parent
status=root/(label+'.status.json')
env=os.environ.copy();env['PATH']=str(root/'toolchain/lean-4.33.1-linux/bin')+os.pathsep+env['PATH'];env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=(root/'lean-path.txt').read_text().strip()
cmd=[str(root/'toolchain/lean-4.33.1-linux/bin/lean'),*flags,filename]
info={'label':label,'cwd':str(root/'diagnostics'),'command':cmd,'started_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'running','environment_overrides':{'LEAN_NUM_THREADS':'1','LEAN_PATH_source':'lean-path.txt'}}
status.write_text(json.dumps(info,indent=2)+'\n')
started=time.monotonic()
with (root/(label+'.log')).open('wb') as log:
 p=subprocess.Popen(cmd,cwd=root/'diagnostics',env=env,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
 try:
  while True:
   try:
    rc=p.wait(timeout=5);break
   except subprocess.TimeoutExpired:
    elapsed=time.monotonic()-started
    try:
     fields=pathlib.Path('/proc/'+str(p.pid)+'/stat').read_text().split()
     sample={'elapsed_s':elapsed,'state':fields[2],'cpu_ticks':int(fields[13])+int(fields[14]),'rss_pages':int(fields[23]),'wchan':pathlib.Path('/proc/'+str(p.pid)+'/wchan').read_text().strip(),'threads':len(list(pathlib.Path('/proc/'+str(p.pid)+'/task').iterdir()))}
     info['last_process_sample']=sample;status.write_text(json.dumps(info,indent=2)+'\n')
    except (OSError,ValueError):pass
    if elapsed>=float(timeout_s) or (root/(label+'.cancel')).exists():raise TimeoutError()
 except (TimeoutError,KeyboardInterrupt) as e:
  os.killpg(p.pid,signal.SIGTERM)
  try:p.wait(timeout=10)
  except subprocess.TimeoutExpired:
   os.killpg(p.pid,signal.SIGKILL);p.wait()
  rc=130 if isinstance(e,KeyboardInterrupt) else 124
usage=resource.getrusage(resource.RUSAGE_CHILDREN)
info.update(status='completed' if rc==0 else 'failed',exit_code=rc,elapsed_seconds=time.monotonic()-started,maxrss_kb=usage.ru_maxrss,user_seconds=usage.ru_utime,sys_seconds=usage.ru_stime,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
status.write_text(json.dumps(info,indent=2)+'\n')
print(json.dumps(info));sys.exit(rc)
