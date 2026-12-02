"""Runner for experiment 20261202-263-sink-denominator.

python3 run.py --out runs/run-N.json            registered fixtures (written once, refuses to overwrite)
python3 run.py --debug --out <path outside runs/> debug fixture only (seed 99001), not registered
"""
import argparse
import datetime
import hashlib
import json
import os
import platform
import sys
import time
from decimal import Decimal

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import fixtures  # noqa: E402
import candidate  # noqa: E402
import oracle  # noqa: E402

BAR = Decimal(1) / Decimal(1024)
STAB = Decimal("1e-45")
VARIANTS = ["R", "C1", "C2", "C3"]


def fixtures_sha(fx):
    return hashlib.sha256(json.dumps(fx, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def evaluate(fx, table):
    # Oracle once per row (it does not depend on the variant).
    orc = {}
    stab_max = Decimal(0)
    for f in fx:
        for ri, r in enumerate(f["rows"]):
            o50 = oracle.oracle_row(r["logits"], r["mask"], f["values"], f["dv"], r["sink"], 50)
            o100 = oracle.oracle_row(r["logits"], r["mask"], f["values"], f["dv"], r["sink"], 100)
            for c in range(f["dv"]):
                d = abs(o50[c] - o100[c])
                if d > stab_max:
                    stab_max = d
            orc[(f["id"], f["profile"], ri)] = o100
    out = {"oracle_stability_max": "%.3e" % stab_max, "oracle_stable": stab_max <= STAB, "variants": {}}
    for v in VARIANTS:
        coords = []
        failed_checks = []
        min_den = None
        max_absn = 0
        for f in fx:
            for ri, r in enumerate(f["rows"]):
                stale = f["rows"][ri - 1]["sink"] if ri > 0 else r["sink"]
                y, den, m, absn = candidate.rule_row(table, r["logits"], r["mask"], f["values"], f["dv"],
                                                     r["sink"], variant=v, stale_sink=stale)
                if min_den is None or den < min_den:
                    min_den = den
                max_absn = max(max_absn, absn)
                o = orc[(f["id"], f["profile"], ri)]
                for c in range(f["dv"]):
                    if y[c] is None:
                        err = None
                        ok = False
                    else:
                        err = abs(Decimal(y[c]) / Decimal(4096) - o[c])
                        ok = err <= BAR
                    rec = {"profile": f["profile"], "fixture": f["id"], "group": f["group"], "row": ri,
                           "coord": c, "y_int": y[c], "oracle": "%.30e" % o[c],
                           "err": None if err is None else "%.12e" % err, "ok_tol": ok,
                           "D": den, "M": m, "sink": r["sink"], "n_legal": sum(r["mask"])}
                    if "anchors" in f:
                        hand = f["anchors"][ri][c]
                        rec["anchor"] = hand
                        rec["ok_anchor"] = (y[c] == hand)
                        if not rec["ok_anchor"]:
                            failed_checks.append("anchor:%s/%s/%d/%d" % (f["profile"], f["id"], ri, c))
                    if not ok:
                        failed_checks.append("tol:%s/%s/%d/%d" % (f["profile"], f["id"], ri, c))
                    coords.append(rec)
        out["variants"][v] = {"coords": coords, "failed_checks": failed_checks,
                              "min_D": min_den, "max_abs_N": max_absn}
    return out, orc


def first_fail_operands(fx, res):
    coords = res["variants"]["R"]["coords"]
    for rec in coords:
        bad = (not rec["ok_tol"]) or (rec.get("ok_anchor") is False)
        if bad:
            f = next(x for x in fx if x["id"] == rec["fixture"] and x["profile"] == rec["profile"])
            r = f["rows"][rec["row"]]
            return {"coord_record": rec, "logits": r["logits"], "mask": r["mask"], "sink": r["sink"],
                    "values_coord": [v[rec["coord"]] for v in f["values"]]}
    return None


def summarise(fx, res, table_guard, width):
    R = res["variants"]["R"]
    by = {}
    for rec in R["coords"]:
        k = rec["profile"] + "/" + rec["group"]
        e = Decimal(rec["err"]) if rec["err"] is not None else None
        cur = by.get(k)
        if cur is None or (e is not None and Decimal(cur["max_err"]) < e):
            by[k] = {"max_err": rec["err"], "at": "%s/%d/%d" % (rec["fixture"], rec["row"], rec["coord"]),
                     "D": rec["D"], "y_int": rec["y_int"], "oracle": rec["oracle"]}
    by_profile = {}
    for rec in R["coords"]:
        p = rec["profile"]
        e = Decimal(rec["err"])
        if p not in by_profile or Decimal(by_profile[p]) < e:
            by_profile[p] = rec["err"]
    anchors_ok = all(rec.get("ok_anchor", True) for rec in R["coords"])
    tol_fail = [c for c in R["failed_checks"] if c.startswith("tol:")]
    controls = {}
    for v in ["C1", "C2", "C3"]:
        V = res["variants"][v]
        for p in ["DS", "INK"]:
            fc = [c for c in V["failed_checks"] if c.split(":", 1)[1].startswith(p + "/")]
            fcR = [c for c in R["failed_checks"] if c.split(":", 1)[1].startswith(p + "/")]
            new = [c for c in fc if c not in fcR]
            controls["%s/%s" % (v, p)] = {"failed_checks": len(fc), "failed_checks_not_failed_by_R": len(new),
                                          "first_new": new[0] if new else None,
                                          "detected_any_failed_check": len(fc) > 0,
                                          "detected_beyond_R": len(new) > 0}
    stop = []
    if not table_guard["ok"]:
        stop.append("table_guard")
    if not width["ok"]:
        stop.append("width")
    if R["min_D"] is None or R["min_D"] <= 0:
        stop.append("nonpositive_D")
    if not res["oracle_stable"]:
        stop.append("oracle_stability")
    ctrl_needed = ["C1/DS", "C1/INK", "C2/DS", "C2/INK", "C3/INK"]
    ctrl_ok = all(controls[k]["detected_any_failed_check"] for k in ctrl_needed)
    if stop:
        verdict = "STOP"
    elif anchors_ok and not tol_fail and ctrl_ok:
        verdict = "PASS"
    else:
        verdict = "FAIL"
    return {"verdict_single_run": verdict, "stop_reasons": stop, "anchors_exact": anchors_ok,
            "tol_failures": len(tol_fail), "first_failing": first_fail_operands(fx, res),
            "max_err_by_profile": by_profile, "max_err_by_profile_group": by,
            "controls": controls, "controls_all_detected": ctrl_ok,
            "coords": len(R["coords"]), "rows": sum(len(f["rows"]) for f in fx),
            "min_D_R": R["min_D"], "max_abs_N_R": R["max_abs_N"]}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--debug", action="store_true")
    a = ap.parse_args()
    if os.path.exists(a.out):
        print("refusing to overwrite", a.out)
        sys.exit(2)
    started = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    t0 = time.time()
    fx = fixtures.debug() if a.debug else fixtures.registered()
    fixtures.check_ranges(fx)
    table, guard = candidate.build_table()
    width = candidate.width_check()
    res, _ = evaluate(fx, table)
    summ = summarise(fx, res, guard, width)
    body = {"experiment": "20261202-263-sink-denominator", "set": "debug" if a.debug else "registered",
            "fixtures_sha256": fixtures_sha(fx), "table_sha256":
            hashlib.sha256(json.dumps(table).encode()).hexdigest(), "table_guard": guard,
            "width_check": width, "summary": summ, "oracle_stability_max": res["oracle_stability_max"],
            "variants": res["variants"]}
    canon = json.dumps(body, sort_keys=True, separators=(",", ":"))
    rec = {"started_utc": started, "seconds": round(time.time() - t0, 3),
           "python": platform.python_version(), "record_sha256": hashlib.sha256(canon.encode()).hexdigest()}
    rec.update(body)
    with open(a.out, "x") as fh:
        json.dump(rec, fh, indent=1, sort_keys=True)
    print(json.dumps({"out": a.out, "verdict": summ["verdict_single_run"], "stop": summ["stop_reasons"],
                      "max_err": summ["max_err_by_profile"], "tol_failures": summ["tol_failures"],
                      "anchors_exact": summ["anchors_exact"], "controls_all_detected": summ["controls_all_detected"],
                      "record_sha256": rec["record_sha256"], "seconds": rec["seconds"]}))


if __name__ == "__main__":
    main()
