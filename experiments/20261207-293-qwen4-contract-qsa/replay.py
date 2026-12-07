"""Five serial fresh processes. Stop on failure or any divergent artifact."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
runs = HERE / 'runs'
runs.mkdir(exist_ok=True)
records = []
with TemporaryDirectory() as tmp:
    for i in range(1, 6):
        dest = Path(tmp) / str(i)
        subprocess.run([sys.executable, '-B', str(HERE / 'run.py'), str(dest)], check=True)
        record = {}
        for filename in ['CONTRACT.json', 'qsa.json']:
            raw = (dest / filename).read_bytes()
            record[filename] = sha256(raw).hexdigest()
            if records and record[filename] != records[0][filename]:
                raise SystemExit(f'STOP: divergent {filename} on replay {i}')
            target = HERE / filename if filename == 'CONTRACT.json' else runs / f'replay-{i}.json'
            target.write_bytes(raw)
        records.append(record)
(runs / 'summary.json').write_text(json.dumps(records, indent=2) + '\n')
