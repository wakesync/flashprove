"""Run from this directory. With --record, emit the immutable receipt files."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

hashes = []
for i in range(5):
    out = subprocess.check_output([sys.executable,'-B','run.py'])
    if i == 0:
        first = out
    elif out != first:
        raise SystemExit('STOP: repeat mismatch')
    hashes.append(hashlib.sha256(out).hexdigest())
report = (json.dumps({'serial_sha256': hashes,'all_numeric_sd':0},indent=2)+'\n').encode()
for filename, data in [('one-run.json',first),('repeats.json',report)]:
    if sys.argv[1:] == ['--record']:
        Path(filename).write_bytes(data)
    else:
        assert Path(filename).read_bytes() == data, filename
print(json.loads(out)['verdict'],hashes)
