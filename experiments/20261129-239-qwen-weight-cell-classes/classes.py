#!/usr/bin/env python3
"""Honest conversion of the trace-read weight cells of a Gated DeltaNet layer, and DESIGN 6.2's class checks.

Research only, no proof. DESIGN.md (experiments/20261109-32-qwen-m3-design, r3) section 5.0 and 6.2 step 1:
  conv taps, gain x sqrt(128), cA = exp(A_log): w = RNE(2^e v), e = exponent_of(max |v|) per tensor (the
      merged research/weight-binding/wb_int.py rule, imported), class [-4,096, 4,095]
  dt_bias: dt_int = RNE(2^12 dt_bias), class [-2^17, 2^17)
  public shifts (e_T) admitted only in 1..24
Only integers, counts and exponents leave this module; no float weight values are reported.
"""
import math, sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research" / "weight-binding"))
import wb_int  # noqa: E402  (merged exponent_of)

F = 12
W_LO, W_HI = -4096, 4095            # [-4,096, 4,095]
DT_LO, DT_HI = -(1 << 17), (1 << 17) - 1   # [-2^17, 2^17)
SHIFT_LO, SHIFT_HI = 1, 24
SP_LO, SP_HI = -8 << F, (8 << F) - 1      # softplus v1 domain [-8, 8) at 2^12: [-32,768, 32,767]


def rne(v, e):
    return np.rint(np.asarray(v, dtype=np.float64) * math.ldexp(1.0, e)).astype(np.int64)


def bf16_to_f32(data, shape):
    u = np.frombuffer(data, dtype="<u2").astype(np.uint32) << 16
    return u.view(np.float32).reshape(shape)


def convert_scaled(v):
    """Per-tensor exponent conversion. Returns (e, ints). Raises on non-finite or all-zero input."""
    v = np.asarray(v, dtype=np.float64)
    if not np.all(np.isfinite(v)):
        raise ValueError("non-finite input")
    largest = float(np.abs(v).max())
    if largest <= 0:
        raise ValueError("all-zero tensor")
    e = wb_int.exponent_of(largest)
    return e, rne(v, e)


def convert_layer(conv1d, norm, a_log, dt_bias):
    """The four tensors of one layer as float32 arrays -> dict of exponents and integer arrays."""
    e_conv, taps = convert_scaled(np.asarray(conv1d, dtype=np.float64).reshape(-1, 4))
    e_gain, gains = convert_scaled(np.asarray(norm, dtype=np.float64) * math.sqrt(128))
    e_A, cA = convert_scaled(np.exp(np.asarray(a_log, dtype=np.float64)))
    dtb = np.asarray(dt_bias, dtype=np.float64)
    if not np.all(np.isfinite(dtb)):
        raise ValueError("non-finite dt_bias")
    dt = rne(dtb, F)
    return dict(e_conv=e_conv, e_gain=e_gain, e_A=e_A, taps=taps, gains=gains, cA=cA, dt=dt)


def out_of_class(ints, lo, hi):
    a = np.asarray(ints, dtype=np.int64)
    return dict(below=int(np.count_nonzero(a < lo)), above=int(np.count_nonzero(a > hi)))


def shift_ok(e):
    return SHIFT_LO <= int(e) <= SHIFT_HI


def sig_bits(ints):
    return np.array([int(abs(int(x))).bit_length() for x in np.asarray(ints).reshape(-1)], dtype=np.int64)


def sp_side(dt):
    """Softplus offset from dt_bias alone, at 2^12: counts below -8, inside [-8, 8), at or above 8."""
    a = np.asarray(dt, dtype=np.int64)
    return dict(below=int(np.count_nonzero(a < SP_LO)), inside=int(np.count_nonzero((a >= SP_LO) & (a <= SP_HI))),
                above=int(np.count_nonzero(a > SP_HI)))


def check_layer(c):
    """Class report of one converted layer: exponents, integer ranges, out-of-class counts and positions."""
    rep = dict(exponents=dict(conv_taps=c["e_conv"], gain_sqrt128=c["e_gain"], cA=c["e_A"], dt_bias=F))
    rep["shift_outside_1_24"] = [k for k in ("conv_taps", "gain_sqrt128", "cA") if not shift_ok(rep["exponents"][k])]
    cls = {}
    for name, key, lo, hi in (("conv_taps", "taps", W_LO, W_HI), ("gains", "gains", W_LO, W_HI),
                              ("cA", "cA", W_LO, W_HI), ("dt_bias", "dt", DT_LO, DT_HI)):
        a = np.asarray(c[key], dtype=np.int64)
        o = out_of_class(a, lo, hi)
        bad = np.argwhere((a < lo) | (a > hi))
        cls[name] = dict(n=int(a.size), min=int(a.min()), max=int(a.max()), class_=[lo, hi],
                         out_below=o["below"], out_above=o["above"],
                         out_positions=[[int(i) for i in p] for p in bad[:20]])
    rep["classes"] = cls
    sb = sig_bits(c["cA"])
    rep["cA_sig_bits"] = dict(min=int(sb.min()), max=int(sb.max()), heads_le_5=int(np.count_nonzero(sb <= 5)),
                              heads_zero=int(np.count_nonzero(sb == 0)), min_head=int(np.argmin(sb)))
    dt = np.asarray(c["dt"], dtype=np.int64)
    rep["softplus_offset"] = dict(dt_int_min=int(dt.min()), dt_int_max=int(dt.max()),
                                  offset_min=int(dt.min()) / 4096, offset_max=int(dt.max()) / 4096,
                                  heads=sp_side(dt),
                                  heads_below_minus8=[int(i) for i in np.flatnonzero(dt < SP_LO)],
                                  heads_at_or_above_8=[int(i) for i in np.flatnonzero(dt > SP_HI)])
    return rep
