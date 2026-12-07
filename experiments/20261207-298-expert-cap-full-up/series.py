"""Run five serial fresh processes; emit shared payload once, with five envelopes."""
import json
from pathlib import Path
import subprocess
import sys

first = None
for i in range(1,6):
    p = subprocess.run([sys.executable,'-B',str(Path(__file__).with_name('run.py'))],capture_output=True,text=True)
    if not p.stdout:
        print(json.dumps(dict(run=i,verdict='STOP',code=p.returncode,error=p.stderr)),flush=True)
        break
    r=json.loads(p.stdout)
    payload=r.pop('payload',None)
    if i==1 and payload:
        first=r['payload_sha256']
        print(json.dumps(payload),flush=True)
    if i>1 and r.get('payload_sha256')!=first:
        r.update(verdict='STOP',reason='repeatability fault')
    print(json.dumps(dict(run=i,**r)),flush=True)
    if p.returncode or r['verdict']=='STOP': break
