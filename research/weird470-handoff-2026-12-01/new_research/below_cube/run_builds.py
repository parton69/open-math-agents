#!/usr/bin/env python3
"""Check the complementary family using the restored pinned Lean environment."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

task = Path(__file__).resolve().parent
root = task.parents[1]
binary = root/'lean-validation/toolchain/lean-4.33.1-linux/bin/lean'
deps = task.parent/'variable_c/build'
build = task/'build'
build.mkdir(exist_ok=True)
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(build), str(deps),
                            (root/'lean-validation/lean-path.txt').read_text().strip()])
records = []
for name in ['BelowCube','BelowCubePrimes','BelowCubeAudit']:
    source = task/(name+'.lean')
    shutil.copyfile(source,build/source.name)
    cmd = [str(binary),'-j1','-M4500','-DautoImplicit=false',
           '-DrelaxedAutoImplicit=false','-o',str(build/(name+'.olean')),
           str(build/source.name)]
    start = time.monotonic()
    with (task/(name+'.build.log')).open('w') as stream:
        code = subprocess.run(cmd,cwd=build,env=env,stdout=stream,
                              stderr=subprocess.STDOUT).returncode
    record = dict(module=name,source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                  source_bytes=source.stat().st_size,exit_code=code,
                  elapsed_seconds=time.monotonic()-start,command=cmd)
    records.append(record)
    (task/'build-report.json').write_text(json.dumps(records,indent=2)+'\n')
    print(json.dumps(record),flush=True)
    if code:
        print((task/(name+'.build.log')).read_text(),flush=True)
        raise SystemExit(code)
