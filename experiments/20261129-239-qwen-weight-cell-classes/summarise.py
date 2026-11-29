#!/usr/bin/env python3
"""summary.json from runs/analysis-A1..A5.json, runs/fetch-*.json and runs/unit-test.json.

Usage: summarise.py <runs_dir> <out.json>
Checks the five analysis runs are equal apart from start time and seconds, then reports the verdict
against the PREREG threshold and the per-layer table. Integers, counts and exponents only.
"""
import json, sys
from pathlib import Path

CLASSES = ("conv_taps", "gains", "cA", "dt_bias")


def strip(r):
    r = dict(r); r.pop("started_utc", None); r.pop("seconds", None); r.pop("run", None)
    return r


def main():
    d, out = Path(sys.argv[1]), sys.argv[2]
    runs = [json.load(open(d / f"analysis-A{k}.json")) for k in range(1, 6)]
    equal = all(strip(r) == strip(runs[0]) for r in runs[1:])
    fetch = {w: json.load(open(d / f"fetch-{w}.json")) for w in ("stock", "abl")}
    unit = json.load(open(d / "unit-test.json"))
    a = runs[0]
    s = dict(source_runs=[f"analysis-A{k}.json" for k in range(1, 6)], runs_equal_apart_from_time=equal,
             analysis_seconds=[r["seconds"] for r in runs], all_ints_sha256=a["all_ints_sha256"],
             unit_test_ok=unit["ok"], unit_test_cases=unit["cases"],
             fetch_all_match={w: f["all_match"] for w, f in fetch.items()},
             fetch_tensors={w: f["n_tensors"] for w, f in fetch.items()},
             fetch_bytes={w: f["bytes_total"] for w, f in fetch.items()}, checkpoints={})
    grand_out = 0
    grand_shift = 0
    for w, cp in a["checkpoints"].items():
        tot = {c: dict(n=0, out_below=0, out_above=0, min=None, max=None) for c in CLASSES}
        exps = {k: set() for k in ("conv_taps", "gain_sqrt128", "cA")}
        shift_bad, table = [], []
        sp = dict(below=0, inside=0, above=0)
        cab = dict(min=None, heads_le_5=0, heads_zero=0)
        out_layers = []
        offmin, offmax = None, None
        for L in cp["layers"]:
            for c in CLASSES:
                x = L["classes"][c]
                t = tot[c]
                t["n"] += x["n"]; t["out_below"] += x["out_below"]; t["out_above"] += x["out_above"]
                t["min"] = x["min"] if t["min"] is None else min(t["min"], x["min"])
                t["max"] = x["max"] if t["max"] is None else max(t["max"], x["max"])
                if x["out_below"] or x["out_above"]:
                    out_layers.append(dict(layer=L["layer"], cls=c, below=x["out_below"], above=x["out_above"],
                                           positions=x["out_positions"]))
            for k in exps:
                exps[k].add(L["exponents"][k])
            for k in L["shift_outside_1_24"]:
                shift_bad.append(dict(layer=L["layer"], tensor=k))
            for k in sp:
                sp[k] += L["softplus_offset"]["heads"][k]
            cs = L["cA_sig_bits"]
            cab["min"] = cs["min"] if cab["min"] is None else min(cab["min"], cs["min"])
            cab["heads_le_5"] += cs["heads_le_5"]; cab["heads_zero"] += cs["heads_zero"]
            so = L["softplus_offset"]
            offmin = so["offset_min"] if offmin is None else min(offmin, so["offset_min"])
            offmax = so["offset_max"] if offmax is None else max(offmax, so["offset_max"])
            table.append(dict(layer=L["layer"], e_conv=L["exponents"]["conv_taps"], e_gain=L["exponents"]["gain_sqrt128"],
                              e_A=L["exponents"]["cA"],
                              taps=[L["classes"]["conv_taps"]["min"], L["classes"]["conv_taps"]["max"]],
                              gains=[L["classes"]["gains"]["min"], L["classes"]["gains"]["max"]],
                              cA=[L["classes"]["cA"]["min"], L["classes"]["cA"]["max"]],
                              dt=[L["classes"]["dt_bias"]["min"], L["classes"]["dt_bias"]["max"]],
                              out=sum(L["classes"][c]["out_below"] + L["classes"][c]["out_above"] for c in CLASSES),
                              cA_min_bits=cs["min"], cA_heads_le5=cs["heads_le_5"],
                              sp_below=so["heads"]["below"], sp_above=so["heads"]["above"],
                              sp_above_heads=so["heads_at_or_above_8"]))
        n_out = sum(t["out_below"] + t["out_above"] for t in tot.values())
        grand_out += n_out; grand_shift += len(shift_bad)
        s["checkpoints"][w] = dict(rev=cp["rev"], n_layers=cp["n_layers"], totals=tot, out_of_class=n_out,
                                   out_of_class_layers=out_layers,
                                   exponents_seen={k: sorted(v) for k, v in exps.items()}, shift_outside_1_24=shift_bad,
                                   cA_sig_bits=cab, softplus_offset_heads=sp,
                                   softplus_offset_range=[offmin, offmax], per_layer=table)
    s["out_of_class_total"] = grand_out
    s["shift_outside_total"] = grand_shift
    passed = (grand_out == 0 and grand_shift == 0 and all(s["fetch_all_match"].values()) and unit["ok"])
    s["verdict"] = "PASS" if passed else "FAIL"
    json.dump(s, open(out, "x"), indent=1)
    print(json.dumps({k: s[k] for k in ("verdict", "out_of_class_total", "shift_outside_total", "runs_equal_apart_from_time",
                                         "fetch_all_match", "unit_test_ok")}))


if __name__ == "__main__":
    main()
