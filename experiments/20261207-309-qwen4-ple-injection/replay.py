"""Five serial fresh processes. No timings or process IDs in hashed bytes."""
from pathlib import Path
import hashlib
import json
import statistics
import subprocess
import sys

runs = []
for i in range(5):
    runs.append(subprocess.check_output([sys.executable,'-B','run.py']))
hashes = [hashlib.sha256(r).hexdigest() for r in runs]
if len(set(hashes)) != 1:
    raise SystemExit('STOP: nondeterministic receipt: '+str(hashes))
Path('one-run.json').write_bytes(runs[0])
rows = [json.loads(r) for r in runs]
spreads = {k:{m:statistics.stdev(r['fixtures'][k]['errors'][m] for r in rows)
              for m in f['errors']} for k,f in rows[0].get('fixtures',{}).items()}
Path('repeats.json').write_text(json.dumps(dict(verdict=rows[0]['verdict'],sha256=hashes,
                                                sample_sd=spreads),indent=2)+'\n')
print(rows[0]['verdict'], hashes[0])
