#!/usr/bin/env python3
"""Unit tests for n4_arith.py. Every expected constant is transcribed from a file on main (named in each test),
not from this lane's own output.

  test_n4_arith.py                 run the tests
  test_n4_arith.py <receipt.json>  run them and write a receipt (once; refuses to overwrite)
"""
import json
import math
import sys
import time
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import n4_arith as A  # noqa: E402

CMAX = 16_711_680


def row(rows, name, sh=None):
    hit = [r for r in rows if r["name"] == name and r["sh"] == sh]
    assert len(hit) == 1, (name, sh, len(hit))
    return hit[0]


class MainConstants(unittest.TestCase):
    """Constants already on main."""

    def test_cmax(self):
        self.assertEqual(A.CMAX, CMAX)

    def test_pr176_prereg_n4(self):
        # experiments/20261113-176-qwen-int-attn/PREREG.md, "The N4 clamp, recomputed"
        self.assertEqual(6 * A.smax(256, 2047), 6_436_161_024)
        self.assertGreater(6 * A.smax(256, 2047), 1 << 32)
        self.assertEqual(6 * A.smax(256, 1665), 4_258_137_600)
        self.assertEqual(A.low(256, 1665, CMAX), 4_291_757_568)
        self.assertEqual(A.low(256, 1666, CMAX), 4_296_873_984)
        self.assertEqual(A.low(256, 1672, 0), 4_294_213_632)
        self.assertEqual(A.low(256, 1673, 0), 4_299_351_552)
        self.assertEqual(A.max_qk_clamp_n4(256, CMAX), 1665)
        self.assertEqual(A.max_qk_clamp_n4(256, 0), 1672)
        self.assertEqual(A.u0_of(12, 8), 2307)
        self.assertEqual(2307 << 12, 9_449_472)

    def test_dh256_rotary_2a(self):
        # research/operators/qwen_ops/DH256-ROTARY.md section 2 and 2a
        self.assertEqual(A.smax(256, 2047), 1_072_693_504)
        self.assertEqual(A.low(256, 2047, CMAX), 6_469_780_992)
        self.assertEqual(A.smax(128, 2047), 536_346_752)
        self.assertEqual(A.low(128, 2047, CMAX), 3_251_700_480)
        self.assertEqual((1 << 32) - A.low(256, 1672, 0), 753_664)
        self.assertEqual((1 << 32) - A.low(256, 1665, CMAX), 3_209_728)
        self.assertEqual(A.smax(256, 1665), 709_689_600)
        self.assertEqual(4 * A.smax(256, 2047) + CMAX, 4_307_485_696)

    def test_dh256_rotary_2c_table(self):
        # DH256-ROTARY.md section 2c: dh 256, b = b_v = 2047, Ty 2^18, Cmax, T 1024, S 12, 33/34 layout
        rows = A.conditions(8, 2047, 2047, 10, 12, 8, [4], 17, digit=33, C_override=CMAX, policy=False)
        want = {
            "af-no-wrap-N1": (4_416_366_444_800, 1_152_921_504_606_846_976),
            "af-no-wrap-N2 first": (288_232_850_187_354_240, 2_305_843_009_213_693_951),
            "af-no-wrap-N2 radix": (262_528, 1_048_576),
            "af-no-wrap-N5": (4_415_297_945_600, 1_152_921_504_606_846_976),
            "af-no-wrap-N6": (565_183_349_063_681, 1_152_921_504_606_846_976),
            "af-no-wrap-N9": (131_072, 1_152_921_504_606_846_976),
        }
        for name, (left, bound) in want.items():
            r = row(rows, name)
            self.assertEqual((r["left"], r["bound"], r["ok"]), (left, bound, True), name)
        r = row(rows, "af-no-wrap-N3", 4)
        self.assertEqual((r["left"], r["bound"], r["ok"]), (1_157_497_687_061_366_272, 2_305_843_009_213_693_951, True))
        r = row(rows, "af-no-wrap-N4", 4)
        self.assertEqual((r["left"], r["bound"], r["ok"]), (6_469_780_992, 8_589_934_592, True))

    def test_dh256_rotary_2c_text(self):
        rows = A.conditions(8, 2047, 2047, 10, 14, 8, [4], 17, digit=33, C_override=CMAX, policy=False)
        self.assertEqual(row(rows, "af-no-wrap-N3", 4)["left"], 1_157_708_793_293_899_264)
        self.assertEqual(len(A.softmax_shapes()), 182)
        self.assertEqual(A.superset_ok(8, 1665, 2047, 32), [])
        self.assertEqual(A.superset_ok(8, 2047, 2047, 33), [])
        self.assertEqual(A.max_qk_clamp_n4(256, CMAX, 33), 2360)
        self.assertEqual(A.low(256, 2360, CMAX), 8_588_525_568)
        self.assertEqual(A.low(256, 2361, CMAX), 8_595_777_024)

    def test_dh256_rotary_2d_table(self):
        u0 = A.u0_of(12, 8)
        want = {(1665, 4): (43_327, 45_634, 88_961, [16]), (1665, 12): (46_204, 48_511, 94_715, [16]),
                (2047, 4): (65_489, 67_796, 133_285, [17]), (2047, 12): (69_837, 72_144, 141_981, [17])}
        for (b, sh), (nHD, lo, hi, ks) in want.items():
            d = A.shd(A.smax(256, b), u0, sh)
            self.assertEqual((d["nHD"], u0 + d["nHD"], u0 + 2 * d["nHD"]), (nHD, lo, hi))
            self.assertEqual(A.kfd_choices(A.smax(256, b), u0, sh), ks)
        for sh in range(4, 13):  # "Every intermediate shift 4..12 ... gives the same respective choice"
            self.assertEqual(A.kfd_choices(A.smax(256, 1665), u0, sh), [16])
            self.assertEqual(A.kfd_choices(A.smax(256, 2047), u0, sh), [17])
        self.assertEqual((u0 << 4, u0 << 12), (36_912, 9_449_472))


class Legacy(unittest.TestCase):
    """The legacy layout: shape()'s verdicts as the source gives them."""

    def test_maverick_dh128_passes(self):
        rows = A.conditions(7, 2047, 2047, 10, 12, 8, list(range(4, 13)), 16)
        bad = [x for x in A.failing(rows) if not x[0].startswith("af-policy-kF rows")]
        self.assertEqual(bad, [])

    def test_dh256_2047_refused_by_n4_and_kf(self):
        rows = A.conditions(8, 2047, 2047, 10, 12, 8, list(range(4, 13)), 16)
        names = {n for n, _ in A.failing(rows)}
        self.assertEqual(names, {"af-no-wrap-N4", "af-policy-kF rows>=u0+nHD"})
        self.assertEqual(len([1 for n, _ in A.failing(rows) if n == "af-no-wrap-N4"]), 9)

    def test_dh256_1665_passes_every_shift(self):
        rows = A.conditions(8, 1665, 2047, 10, 12, 8, list(range(4, 13)), 16)
        self.assertTrue(A.all_ok(rows), A.failing(rows))

    def test_n4_strict_boundary(self):
        self.assertTrue(row(A.conditions(8, 1665, 2047, 10, 12, 8, [4], 16, C_override=CMAX, policy=False),
                            "af-no-wrap-N4", 4)["ok"])
        self.assertFalse(row(A.conditions(8, 1666, 2047, 10, 12, 8, [4], 16, C_override=CMAX, policy=False),
                             "af-no-wrap-N4", 4)["ok"])
        # strict "<": a left side equal to the bound must be refused
        r = dict(left=1 << 32, bound=1 << 32)
        self.assertFalse(r["left"] < r["bound"])

    def test_digit_argument(self):
        with self.assertRaises(ValueError):
            A.conditions(8, 2047, 2047, 10, 12, 8, [4], 16, digit=34)

    def test_sh_out_of_policy(self):
        self.assertFalse(A.all_ok(A.conditions(8, 1665, 2047, 10, 12, 8, [3], 16)))
        self.assertFalse(A.all_ok(A.conditions(8, 1665, 2047, 10, 12, 8, [13], 16)))

    def test_softmax_policy(self):
        self.assertFalse(A.all_ok(A.conditions(8, 1665, 2047, 12, 12, 8, [4], 16)))  # lt + S + 1 = 25
        with self.assertRaises(ValueError):
            A.u0_of(15, 8)

    def test_wide33_needs_kfd17(self):
        self.assertTrue(A.all_ok(A.conditions(8, 2047, 2047, 10, 12, 8, list(range(4, 13)), 17, digit=33)))
        self.assertFalse(A.all_ok(A.conditions(8, 2047, 2047, 10, 12, 8, list(range(4, 13)), 16, digit=33)))


class ValueCell(unittest.TestCase):
    """The value clamp enters shape() only through N6's first term."""

    def test_n6_reproduces_main_at_2047(self):
        self.assertEqual(A.n6_left(10, 12, 2047), 565_183_349_063_681)  # DH256-ROTARY.md 2c

    def test_n6_term(self):
        TS = (1 << 10) << 12
        self.assertEqual(A.n6_left(10, 12, 4095) - A.n6_left(10, 12, 2047), 2 * TS * 2048)
        self.assertEqual(A.n6_left(10, 12, 4095), 565_183_349_063_681 + 2 * TS * 2048)

    def test_only_n6_moves_with_bv(self):
        a = A.conditions(8, 1665, 2047, 10, 12, 8, list(range(4, 13)), 16)
        b = A.conditions(8, 1665, 4095, 10, 12, 8, list(range(4, 13)), 16)
        diff = [x["name"] for x, y in zip(a, b) if x != y]
        self.assertEqual(diff, ["af-no-wrap-N6"])
        self.assertTrue(A.all_ok(b))

    def test_max_v_clamp_boundary(self):
        for lt, S in ((10, 12), (16, 7), (2, 1), (9, 14)):
            bv = A.max_v_clamp_n6(lt, S)
            self.assertLess(A.n6_left(lt, S, bv), A.P2)
            self.assertGreaterEqual(A.n6_left(lt, S, bv + 1), A.P2)
            self.assertGreater(bv, 4095)

    def test_v13_superset(self):
        self.assertEqual(A.superset_ok(8, 1665, 4095, 32), [])
        self.assertEqual(A.superset_ok(8, 2047, 4095, 33), [])

    def test_fc_rows(self):
        self.assertEqual(A.fc_row_max(2047, 2048), 65535 + (4095 << 28))
        self.assertLess(A.fc_row_max(4095, 4096), 1 << 41)
        self.assertEqual((4096 << 28), 1 << 40)   # the encoding offset of a 13-bit clamp output
        self.assertEqual((2048 << 28), 1 << 39)   # legacy: vf_layers_check.inc's 2^39

    def test_site_o_formula(self):
        # cp_verify.cpp site(): k = 16, form 0, four limbs: SP 2^32, Qb 2^31, t = 0
        dq = 6144
        ul, ub, wl, wb = A.site_o(16, 0, dq, 2048)
        self.assertEqual(ul, (1 << 32) << 16)
        self.assertEqual(wl, dq * 2048 * 4096 + (1 << 15) + ((1 << 31) << 16))
        self.assertEqual((ub, wb), (1 << 60, 1 << 60))
        ul, ub, wl, wb = A.site_o(8, 1, dq, 4096)  # k < 16: everything shifted by t = 8, form 1 adds 2^16 (Ty + 128)
        self.assertEqual(wl, ((dq * 4096 * 4096 + (1 << 7) + ((1 << 31) << 8)) << 8) + (1 << 16) * ((1 << 18) + 128))
        self.assertEqual(ul, (1 << 32) << 16)

    def test_site_o_no_verdict_change(self):
        for limbs in (4, 5):
            t = A.site_o_table(6144, (2048, 4096), limbs)
            self.assertEqual(t["differs"], [])


class U0(unittest.TestCase):
    def test_u0_matches_float_table_rule(self):
        """Cross-check only (floats, this platform): the verifier's loop, nearbyint(2^S exp(-u / 2^rx)) == 0."""
        for S in range(1, 15):
            for rx in (1, 4, 8, 12):
                u = 0
                while round(math.ldexp(1.0, S) * math.exp(-u / math.ldexp(1.0, rx))) != 0:
                    u += 1
                self.assertEqual(A.u0_of(S, rx), u, (S, rx))

    def test_ln2_interval(self):
        lo, hi, Q = A.ln2_interval()
        self.assertLess(lo, hi)
        self.assertLess(Fraction(lo, Q), Fraction(6931471805599454, 10 ** 16))
        self.assertGreater(Fraction(hi, Q), Fraction(6931471805599453, 10 ** 16))
        self.assertLess(hi - lo, Q >> 200)


class Fit(unittest.TestCase):
    def test_fit_exact_boundaries(self):
        self.assertEqual(A.fit_exponent(Fraction(2047, 2048), 2047), 11)
        self.assertEqual(A.fit_exponent(Fraction(2047, 2048) + Fraction(1, 2 ** 60), 2047), 10)
        self.assertEqual(A.fit_exponent(Fraction(1), 2047), 10)
        self.assertEqual(A.fit_exponent(Fraction(4096), 2047), -2)
        self.assertEqual(A.fit_exponent(Fraction(1), 4095), 11)

    def test_fit_margin(self):
        self.assertEqual(A.fit_exponent(Fraction(1), 2047, Fraction(1)), 10)
        self.assertEqual(A.fit_exponent(Fraction(1), 2047, Fraction(2)), 9)
        self.assertEqual(A.fit_exponent(Fraction(3, 2), 4095, Fraction(5, 4)), 11)   # 1.875 * 2^11 = 3840
        self.assertEqual(A.fit_exponent(Fraction(3, 2), 4095, Fraction(3, 2)), 10)   # 2.25 * 2^11 = 4608
        with self.assertRaises(ValueError):
            A.fit_exponent(Fraction(1), 2047, Fraction(1, 2))
        with self.assertRaises(ValueError):
            A.fit_exponent(Fraction(0), 2047)

    def test_fit_reproduces_pr178_table(self):
        # experiments/20261113-176-qwen-int-attn/RESULTS.md sections 3 and 5: layer 15 max |v| 6.7523 has E_v 8 at
        # 2,047 and 7 at 1,665; layer 23 max |v| 13.8457 has E_v 7 and 6. (4-decimal values as printed there.)
        self.assertEqual(A.fit_exponent(Fraction(67523, 10000), 2047), 8)
        self.assertEqual(A.fit_exponent(Fraction(67523, 10000), 1665), 7)
        self.assertEqual(A.fit_exponent(Fraction(138457, 10000), 2047), 7)
        self.assertEqual(A.fit_exponent(Fraction(138457, 10000), 1665), 6)

    def test_sh_rule(self):
        self.assertEqual(A.sh_rule(11, 7), (11, 10, None))
        self.assertEqual(A.sh_rule(11, 6), (11, 9, None))
        self.assertEqual(A.sh_rule(13, 8)[:2], (12, 12))
        self.assertEqual(A.sh_rule(5, 5)[:2], (7, 4))


class Report(unittest.TestCase):
    def test_report_shape(self):
        r = A.report()
        self.assertEqual(r["u0_S12_rx8"], 2307)
        by = {(x["layout"], x["bv"]): x for x in r["layouts"]}
        self.assertFalse(by[("legacy-2047", 2047)]["all_ok"])
        self.assertFalse(by[("legacy-2047", 4095)]["all_ok"])
        for k in (("narrow-1665", 2047), ("narrow-1665", 4095), ("wide33", 2047), ("wide33", 4095)):
            self.assertTrue(by[k]["all_ok"], k)
            self.assertEqual(by[k]["superset_failures"], 0)


if __name__ == "__main__":
    receipt = sys.argv.pop(1) if len(sys.argv) > 1 and sys.argv[1].endswith(".json") else None
    t0 = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    res = unittest.TextTestRunner(verbosity=1).run(suite)
    if receipt:
        dst = Path(receipt)
        if dst.exists():
            sys.exit("REFUSED: %s exists (run files are written once)" % dst.name)
        dst.write_text(json.dumps(dict(t_start=t0, suite="test_n4_arith.py", tests=res.testsRun,
                                       failures=len(res.failures), errors=len(res.errors),
                                       ok=res.wasSuccessful()), indent=1) + "\n")
    sys.exit(0 if res.wasSuccessful() else 1)
