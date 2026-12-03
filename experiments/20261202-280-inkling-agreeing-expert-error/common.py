"""Receipt handling and immutable experiment references."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import resource
import sys

HERE = Path(__file__).resolve().parent
F = HERE.parent / '20261121-228-inkling-layer0-fidelity'
R = HERE.parent / '20261202-254-inkling-router-repair'
W = HERE.parent / '20261202-262-inkling-router-input'
RUNS = HERE / 'runs'
PROMPTS = {'original': {'p02-ordinary-paragraph': 109}, 'heldout': {'h02': 17, 'h07': 16, 'h08': 9}}


def check(ok, site):
    if not ok:
        raise ValueError(site)


def now():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def load(p):
    return json.loads(p.read_bytes())


def dump(p, obj):
    with p.open('x') as out:
        json.dump(obj, out, indent=2, allow_nan=False)
        out.write('\n')


def digest(b):
    return hashlib.sha256(b).hexdigest()


def filehash(p):
    with p.open('rb') as src:
        return hashlib.file_digest(src, 'sha256').hexdigest()


def receipt(name, fn, *args):
    # Single Python process (BLAS threads share its address space). Reserve headroom
    # below the RSS limit for launch wrappers; address-space limiting is conservative.
    resource.setrlimit(resource.RLIMIT_AS, (3_800_000_000, 3_800_000_000))
    RUNS.mkdir(exist_ok=True)
    target = RUNS / (name + '.json')
    with target.open('x') as out:
        rec = {'stage': name, 'utc_start': now(), 'status': 'STOP'}
        try:
            fn(rec, *args)
            rec['status'] = 'PASS'
        except Exception as err:
            rec['error_type'] = type(err).__name__
            # Our own guard sites do not contain paths or tensor data.
            if type(err) is ValueError and err.__traceback__:
                trace = err.__traceback__
                while trace.tb_next:
                    trace = trace.tb_next
                if trace.tb_frame.f_code is check.__code__:
                    rec['site'] = str(err)
            raise
        finally:
            rec.update(utc_end=now(), peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
            json.dump(rec, out, indent=2, allow_nan=False)
            out.write('\n')
