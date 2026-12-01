"""Compile selected research modules with a 4200 MB Lean memory cap, authorized for the final complex-root interface import footprint."""
from pathlib import Path
import hashlib, json, os, resource, subprocess, sys, time

work = Path('/workspace/scratch/4163180ef221/integration470/new_research')
project = Path('/workspace/scratch/4163180ef221/integration470/repo/.oma/formal-conjectures')
bindir = Path('/workspace/scratch/4163180ef221/integration470/toolchain/lean-4.33.1-linux/bin')
deps = work / 'dependencies'
env = os.environ.copy()
env['PATH'] = str(bindir) + ':' + env.get('PATH', '')
path = subprocess.check_output([str(bindir/'lake'), 'env', 'printenv', 'LEAN_PATH'],
                              cwd=project, env=env, text=True).strip()
env['LEAN_PATH'] = str(deps) + ':' + path
options = ['-j1', '-M4200', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
report = work/'roots-build-report.json'
records = json.loads(report.read_text()) if report.exists() else []
for name in sys.argv[1:]:
    inp = work/(name+'.lean')
    log = work/(name+'.build.log')
    print('Checking '+name, flush=True)
    start = time.monotonic()
    with log.open('w') as stream:
        result = subprocess.run([str(bindir/'lean'), *options, '-R', str(work),
                                 '-o', str(deps/(name+'.olean')), str(inp)],
                                cwd=project, env=env, stdout=stream, stderr=subprocess.STDOUT)
    record = {'module': name, 'sha256': hashlib.sha256(inp.read_bytes()).hexdigest(),
              'exit_code': result.returncode, 'seconds': round(time.monotonic()-start,3),
              'lean_options': options, 'log': str(log),
              'process_peak_rss_kb': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
    records = [r for r in records if r['module'] != name] + [record]
    report.write_text(json.dumps(records, indent=2)+'\n')
    print(json.dumps(record), flush=True)
    if result.returncode:
        print(log.read_text(), flush=True)
        raise SystemExit(result.returncode)
