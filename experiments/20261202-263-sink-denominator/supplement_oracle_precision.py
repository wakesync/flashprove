"""POST-REVIEW supplement for experiment 20261202-263-sink-denominator (PREREG amendment A2).

Not part of the five registered runs and decides no bar. Imports only the unchanged
fixtures.py and oracle.py and the standard library; never imports or calls the candidate
rule or any control variant.

For every registered fixture, row and coordinate it evaluates oracle.oracle_row at 50 and at
100 significant digits and writes ONE file with lossless decimal strings at both precisions,
the operands once per fixture (values) and once per row (logits, mask, sink), keyed by
profile, fixture id, row and coordinate. Then it runs the acceptance check fixed in A2:
  (a) whole-set fixture hash equals fixtures_sha256 in runs/run-1.json;
  (b) 234 coordinates;
  (c) for every coordinate, float(new 100-digit value) equals float(stored oracle string)
      for rule R in each of runs/run-1.json .. run-5.json.
A mismatch is reported, not repaired.

python3 supplement_oracle_precision.py --out runs/post-review-oracle-precision.json
(refuses to overwrite; use a fresh path to reproduce, e.g. --out /tmp/oracle-precision-check.json)
"""
import argparse
import datetime
import hashlib
import json
import os
import sys
import time
from decimal import Decimal

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import fixtures  # noqa: E402
import oracle  # noqa: E402

RUNS = [os.path.join(HERE, "runs", "run-%d.json" % i) for i in range(1, 6)]
EXPECTED_COORDS = 234


def canon_sha(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def key(profile, fid, row, coord):
    return "%s/%s/%d/%d" % (profile, fid, row, coord)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    if os.path.exists(a.out):
        print("refusing to overwrite", a.out)
        sys.exit(2)
    started = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    t0 = time.time()

    fx = fixtures.registered()
    fixtures.check_ranges(fx)
    set_sha = canon_sha(fx)

    out_fixtures = []
    coords = {}
    stab_max = Decimal(0)
    for f in fx:
        rows = []
        for ri, r in enumerate(f["rows"]):
            o50 = oracle.oracle_row(r["logits"], r["mask"], f["values"], f["dv"], r["sink"], 50)
            o100 = oracle.oracle_row(r["logits"], r["mask"], f["values"], f["dv"], r["sink"], 100)
            rows.append({"row": ri, "logits": r["logits"], "mask": r["mask"], "sink": r["sink"]})
            for c in range(f["dv"]):
                d = abs(o50[c] - o100[c])
                if d > stab_max:
                    stab_max = d
                coords[key(f["profile"], f["id"], ri, c)] = {
                    "profile": f["profile"], "fixture": f["id"], "row": ri, "coord": c,
                    "y_O50": str(o50[c]), "y_O100": str(o100[c])}
        out_fixtures.append({"profile": f["profile"], "fixture": f["id"], "group": f["group"],
                             "fixture_sha256": canon_sha(f), "dv": f["dv"], "values": f["values"],
                             "rows": rows})

    # Acceptance check (A2), against the registered run files, read only.
    stored = []
    for p in RUNS:
        rec = json.load(open(p))
        stored.append((os.path.relpath(p, HERE), rec))
    check_hash = stored[0][1]["fixtures_sha256"] == set_sha
    check_count = len(coords) == EXPECTED_COORDS
    mismatches = []
    compared = 0
    for name, rec in stored:
        rcoords = rec["variants"]["R"]["coords"]
        seen = set()
        for c in rcoords:
            k = key(c["profile"], c["fixture"], c["row"], c["coord"])
            seen.add(k)
            if k not in coords:
                mismatches.append({"run": name, "key": k, "why": "key missing from supplement"})
                continue
            compared += 1
            if float(Decimal(coords[k]["y_O100"])) != float(c["oracle"]):
                mismatches.append({"run": name, "key": k, "why": "binary64 differs",
                                   "stored": c["oracle"], "new_100": coords[k]["y_O100"]})
        for k in coords:
            if k not in seen:
                mismatches.append({"run": name, "key": k, "why": "key missing from run file"})
    check_values = not mismatches
    result = "PASS" if (check_hash and check_count and check_values) else "MISMATCH"

    body = {
        "label": "POST-REVIEW supplement (PREREG amendment A2); not part of the five registered runs; decides no bar; candidate rule never called",
        "experiment": "20261202-263-sink-denominator",
        "started_utc": started,
        "fixtures_sha256_set": set_sha,
        "precisions_digits": [50, 100],
        "value_format": "str() of the Decimal at its computing precision (lossless); real value units",
        "coords_count": len(coords),
        "oracle_50_vs_100_max_abs_diff": str(stab_max),
        "fixtures": out_fixtures,
        "coords": [coords[k] for k in coords],
        "acceptance_check": {
            "registered_in": "PREREG.md amendment A2",
            "a_fixture_set_hash_equals_run1": check_hash,
            "b_coords_count_is_234": check_count,
            "c_binary64_equal_in_all_five_runs": check_values,
            "comparisons": compared,
            "mismatch_count": len(mismatches),
            "first_mismatch": mismatches[0] if mismatches else None,
            "result": result,
        },
    }
    body["seconds"] = round(time.time() - t0, 3)
    with open(a.out, "x") as fh:
        json.dump(body, fh, indent=1, sort_keys=True)
    print(json.dumps({"out": a.out, "result": result, "coords": len(coords), "comparisons": compared,
                      "mismatches": len(mismatches), "hash_ok": check_hash,
                      "stab_max": "%.3e" % stab_max, "seconds": body["seconds"]}))


if __name__ == "__main__":
    main()
