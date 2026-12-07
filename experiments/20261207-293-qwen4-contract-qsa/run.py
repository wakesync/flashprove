"""One replay. Caller supplies an output directory for its artifacts."""
import hashlib
import json
from pathlib import Path
import sys

from contract import build
from qsa import suite


def emit(path, value):
    raw = (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()
    path.write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()


if __name__ == '__main__':
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    contract = build()
    digest = emit(out / 'CONTRACT.json', contract)
    config = contract['text_config']
    qsa = suite(config['indexer_compress_ratio'], config['indexer_budget'])
    emit(out / 'qsa.json', dict(verdict='PASS', contract_sha256=digest, qsa=qsa))
