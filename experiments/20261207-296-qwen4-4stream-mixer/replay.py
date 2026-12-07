"""Five serial, fresh-process repeats, byte comparison (including all errors)."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
previous = None
hashes = []
for _ in range(5):
    raw = subprocess.check_output([sys.executable, 'measure.py'], cwd=here,
                                  env=dict(os.environ, OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1'))
    if previous is not None and previous != raw:
        raise RuntimeError('STOP: repeat mismatch')
    hashes.append(hashlib.sha256(raw).hexdigest())
    previous = raw
(here/'one-run.json').write_bytes(raw)
(here/'repeats.json').write_text(json.dumps(hashes, indent=2)+'\n')
