#!/usr/bin/env python3
"""Unit test U of the PREREG: converter and class checks on synthetic values at every class edge. No weights.

Usage: test_classes.py <out.json>   (writes one run file; exits non-zero on any failure)
"""
import json, math, sys, time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import classes as C  # noqa: E402

results = []


def check(name, cond):
    results.append(dict(case=name, ok=bool(cond)))
    if not cond:
        print("FAIL", name, flush=True)


def main():
    out = Path(sys.argv[1])
    start = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    # Exponent rule at the 4,095 / 4,095.5 boundary.
    e, w = C.convert_scaled([4095.0 / 4096, 0.1])          # 2^12 * x = 4095 exactly, e = 12
    check("largest rounds to 4095 keeps e", e == 12 and w.max() == 4095)
    e, w = C.convert_scaled([4095.4 / 4096])
    check("4095.4 at e=12 keeps e", e == 12 and w.max() == 4095)
    e, w = C.convert_scaled([4095.5 / 4096])                # would round to 4096 at e = 12, so e = 11
    check("4095.5 drops e by one", e == 11 and w.max() == 2048)
    e, w = C.convert_scaled([0.5])                          # power of two: 0.5 * 2^12 = 2048 <= 4095.5, e = 12
    check("power of two 0.5", e == 12 and w.max() == 2048)
    e, w = C.convert_scaled([1.0])
    check("power of two 1.0", e == 11 and w.max() == 2048)
    e, w = C.convert_scaled([0.3, 0.3, 0.3])
    check("all equal", len(set(w.tolist())) == 1 and abs(int(w[0])) <= 4095 and abs(int(w[0])) >= 2048)
    e, w = C.convert_scaled([-0.7, 0.2])
    check("negative extreme", w.min() >= -4095 and w.min() <= -2048 and e == 12)
    e, w = C.convert_scaled(np.array([-1.0, 1.0]) * 3.7e-3)
    check("small tensor large e", w.max() <= 4095 and w.max() >= 2048 and C.shift_ok(e))
    for bad in ([float("nan"), 1.0], [float("inf")], [0.0, 0.0]):
        try:
            C.convert_scaled(bad)
            check("refuse %r" % bad, False)
        except ValueError:
            check("refuse %r" % bad, True)
    # Weight class edges.
    o = C.out_of_class([-4096, 4095], C.W_LO, C.W_HI)
    check("w class edges in", o == dict(below=0, above=0))
    o = C.out_of_class([-4097, 4096, 0], C.W_LO, C.W_HI)
    check("w class edges out", o == dict(below=1, above=1))
    # dt class edges, as integers and through RNE from dt_bias values.
    o = C.out_of_class([-(1 << 17), (1 << 17) - 1], C.DT_LO, C.DT_HI)
    check("dt class edges in", o == dict(below=0, above=0))
    o = C.out_of_class([-(1 << 17) - 1, 1 << 17], C.DT_LO, C.DT_HI)
    check("dt class edges out", o == dict(below=1, above=1))
    dt = C.rne([-32.0, 32.0 - 1 / 4096, 32.0, -32.0 - 1 / 4096], C.F)
    check("dt RNE lands on edges", dt.tolist() == [-(1 << 17), (1 << 17) - 1, 1 << 17, -(1 << 17) - 1])
    dt = C.rne([(2 * 1000 + 1) / 8192, (2 * 1001 + 1) / 8192, -(2 * 1000 + 1) / 8192], C.F)   # x.5 ties
    check("dt RNE half-even", dt.tolist() == [1000, 1002, -1000])
    dt = C.rne([32.0 - 0.5 / 4096, 32.0 - 1.5 / 4096], C.F)   # ties at the top edge: 131071.5 -> 131072, 131070.5 -> 131070
    check("dt RNE tie at the top edge", dt.tolist() == [1 << 17, (1 << 17) - 2]
          and C.out_of_class(dt, C.DT_LO, C.DT_HI) == dict(below=0, above=1))
    # Shift admission.
    check("shift 1 and 24 admitted", C.shift_ok(1) and C.shift_ok(24))
    check("shift 0 and 25 refused", not C.shift_ok(0) and not C.shift_ok(25))
    # Softplus offset edges at 2^12.
    s = C.sp_side([-32768, -32769, 32767, 32768])
    check("softplus offset edges", s == dict(below=1, inside=2, above=1))
    # Significant bits.
    check("sig bits", C.sig_bits([0, 1, 31, 32, -31]).tolist() == [0, 1, 5, 6, 5])
    # A whole synthetic layer through check_layer, with planted out-of-class values.
    rng = np.random.default_rng(23900)
    conv = rng.uniform(-0.5, 0.5, size=(10240, 1, 4)).astype(np.float32)
    norm = rng.uniform(0.5, 1.5, size=128).astype(np.float32)
    alog = rng.uniform(-5, 2, size=48).astype(np.float32)
    dtb = rng.uniform(-6, 6, size=48).astype(np.float32)
    dtb[7] = 40.0      # dt_int 163,840: above the dt class
    dtb[9] = -9.0      # offset below -8, in class
    c = C.convert_layer(conv, norm, alog, dtb)
    r = C.check_layer(c)
    check("synthetic layer taps in class", r["classes"]["conv_taps"]["out_below"] == 0 and r["classes"]["conv_taps"]["out_above"] == 0)
    check("synthetic layer per-tensor max 2048..4095", 2048 <= int(np.abs(c["taps"]).max()) <= 4095
          and 2048 <= int(np.abs(c["gains"]).max()) <= 4095 and 2048 <= int(np.abs(c["cA"]).max()) <= 4095)
    check("synthetic dt planted above", r["classes"]["dt_bias"]["out_above"] == 1 and r["classes"]["dt_bias"]["out_positions"] == [[7]])
    check("synthetic softplus below -8 includes head 9", 9 in r["softplus_offset"]["heads_below_minus8"])
    check("synthetic softplus above 8 includes head 7", 7 in r["softplus_offset"]["heads_at_or_above_8"])
    check("synthetic no shift outside", r["shift_outside_1_24"] == [])
    # Hand-made converted layer with a tap outside the class (a dishonest conversion) must be counted.
    c2 = dict(c); c2["taps"] = c["taps"].copy(); c2["taps"][5, 2] = 4096
    r2 = C.check_layer(c2)
    check("planted tap 4096 counted with position", r2["classes"]["conv_taps"]["out_above"] == 1
          and r2["classes"]["conv_taps"]["out_positions"] == [[5, 2]])
    c3 = dict(c); c3["e_A"] = 25
    check("planted exponent 25 reported", C.check_layer(c3)["shift_outside_1_24"] == ["cA"])
    # BF16 decode.
    raw = np.array([0x3F80, 0xBF00, 0x0000], dtype="<u2").tobytes()   # 1.0, -0.5, 0
    check("bf16 decode", C.bf16_to_f32(raw, (3,)).tolist() == [1.0, -0.5, 0.0])
    ok = all(x["ok"] for x in results)
    json.dump(dict(run="U", started_utc=start, cases=len(results), failed=[x["case"] for x in results if not x["ok"]],
                   ok=ok, results=results, note="synthetic values only, numpy seed 23900; no weights"),
              open(out, "x"), indent=1)
    print("unit test", "ok" if ok else "FAILED", len(results), "cases")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
