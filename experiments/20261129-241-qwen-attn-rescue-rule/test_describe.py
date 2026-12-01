#!/usr/bin/env python3
"""Unit tests for describe.py on synthetic records with made-up values only. No number of PR #178 or PR #206 is
used: the layer ids, prompt names, exponents and errors below are invented so that every expected answer can be
worked out by hand.

  test_describe.py                 run the tests
  test_describe.py <receipt.json>  run them and write a receipt (once; refuses to overwrite)
"""
import json
import sys
import tempfile
import time
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import describe as D  # noqa: E402

LAYERS = (3, 7, 11, 15)
PROMPTS = ("s1", "s2", "s3")
NH = 24

# Synthetic design (hand-checkable):
#   layer 3: v-only (E_v 8 -> 7), every cell's error exactly doubles          -> rho_v = 2
#   layer 7: q-only (E_q 11 -> 10), every cell's error x 1.25                 -> rho_q = 1.25
#   layer 11: same exponents, same errors                                      -> kind "same", rho = 1
#   layer 15: mixed (q and v both drop)                                        -> not used
E2047 = {3: (11, 7, 8), 7: (11, 7, 6), 11: (11, 6, 5), 15: (11, 6, 7)}
E1665 = {3: (11, 7, 7), 7: (10, 7, 6), 11: (11, 6, 5), 15: (10, 6, 6)}
BASE = {3: 0.004, 7: 0.006, 11: 0.012, 15: 0.008}
FACT = {3: 2.0, 7: 1.25, 11: 1.0, 15: 3.0}
MX = {3: (0.5, 10.0, 6.0), 7: (0.5, 10.0, 24.0), 11: (0.5, 20.0, 48.0), 15: (0.5, 20.0, 12.0)}
MAXW = {"s1": 1000, "s2": 1200, "s3": 1500}


def make(dirpath, mutate=None):
    lay, cells, rows = [], [], []
    for arm, cl in D.ARMS.items():
        for l in LAYERS:
            Eq, Ek, Ev = (E2047 if arm == "C2047" else E1665)[l]
            lay.append(dict(arm=arm, layer=l, clamp=cl, mx_q=MX[l][0], mx_k=MX[l][1], mx_v=MX[l][2], Eq=Eq, Ek=Ek,
                            Ev=Ev, sh=Eq + Ek - 8, q_maxw=1500, k_maxw=1400, v_maxw=1300))
            for p in PROMPTS:
                rows.append(dict(arm=arm, layer=l, prompt=p, q_maxw=MAXW[p], k_maxw=MAXW[p] - 100,
                                 v_maxw=MAXW[p] + (300 if (l, p) == (7, "s3") else 0)))
                for h in range(NH):
                    base = BASE[l] * (1 + 0.01 * h)
                    cells.append(dict(arm=arm, layer=l, prompt=p, head=h,
                                      rel_y=base * (FACT[l] if arm == "C1665" else 1.0)))
    if mutate:
        mutate(lay, cells, rows)
    d = Path(dirpath)
    for name, recs in (("layers.jsonl", lay), ("cells.jsonl", cells), ("prompt-rows.jsonl", rows)):
        (d / name).write_text("".join(json.dumps(r) + "\n" for r in recs))
    return d


class Synthetic(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = make(self.tmp.name)
        self.L, self.C, self.P, self.prompts = D.load(self.dir, LAYERS, len(PROMPTS), NH)

    def tearDown(self):
        self.tmp.cleanup()

    def test_load_counts(self):
        self.assertEqual((len(self.L), len(self.P), len(self.C)), (8, 24, 576))

    def test_d2_kinds_and_ratios(self):
        per, summ = D.d2(self.L, self.C, self.prompts, LAYERS, NH)
        self.assertEqual([per[l]["kind"] for l in LAYERS], ["v-only", "q-only", "same", "mixed"])
        self.assertAlmostEqual(per[3]["rho"], 2.0, places=12)
        self.assertAlmostEqual(per[7]["rho"], 1.25, places=12)
        self.assertAlmostEqual(per[11]["rho"], 1.0, places=12)
        self.assertEqual(summ["v"]["layers"], [3])
        self.assertEqual(summ["q"]["layers"], [7])
        self.assertIsNone(summ["k"])
        self.assertAlmostEqual(summ["v"]["rho_min"], 2.0, places=12)

    def test_d2_two_bit_drop_is_mixed(self):
        tmp = tempfile.TemporaryDirectory()

        def mut(lay, cells, rows):
            for r in lay:
                if r["arm"] == "C1665" and r["layer"] == 3:
                    r["Ev"] = 6          # two bits on v only: not a one-bit natural experiment
        L, C, P, pr = D.load(make(tmp.name, mut), LAYERS, len(PROMPTS), NH)
        per, summ = D.d2(L, C, pr, LAYERS, NH)
        self.assertEqual(per[3]["kind"], "mixed")
        self.assertIsNone(summ["v"])
        tmp.cleanup()

    def test_decide(self):
        _, summ = D.d2(self.L, self.C, self.prompts, LAYERS, NH)
        dec = D.decide(summ)
        self.assertEqual((dec["bottleneck"], dec["primary"], dec["alternative"]), ("v", "V13", "PKV"))
        self.assertEqual(D.decide(dict(q=dict(rho_min=1.5), k=None, v=dict(rho_min=1.2)))["primary"], "HQ")
        self.assertIsNone(D.decide(dict(q=dict(rho_min=1.1), k=dict(rho_min=1.9), v=dict(rho_min=1.2)))["primary"])
        self.assertIsNone(D.decide(dict(q=None, k=None, v=None))["primary"])

    def test_d1(self):
        d1 = D.d1(self.L, self.C, self.P, self.prompts, LAYERS, NH, 4)
        self.assertEqual(d1[3]["E"], dict(q=11, k=7, v=8))
        self.assertAlmostEqual(d1[3]["occupancy"]["v"], 1300 / 2047)
        # heads 0..23 at base (1 + 0.01 h): median over heads = base * 1.115
        self.assertAlmostEqual(d1[11]["median"], 0.012 * 1.115, places=12)
        self.assertEqual(d1[11]["over_bar"], 72)
        self.assertFalse(d1[11]["passes"])
        self.assertTrue(d1[3]["passes"])
        # kv group g holds heads 6g..6g+5: median = base * (1 + 0.01 (6g + 2.5))
        self.assertAlmostEqual(d1[3]["group_median"][2], 0.004 * 1.145, places=12)
        self.assertEqual(d1[3]["group_n"], 18)

    def test_d3(self):
        d3 = D.d3(self.P, self.prompts, LAYERS)
        # q: s3 = 1500 against the rest's 1200 on every layer -> 5/4
        self.assertEqual(d3["q"]["r"], [5, 4])
        # k: 1400 / 1100
        self.assertEqual(d3["k"]["r"], [14, 11])
        # v: layer 7, s3 = 1800 against 1200 -> 3/2
        self.assertEqual(d3["v"]["r"], [3, 2])
        self.assertEqual((d3["v"]["layer"], d3["v"]["prompt"]), (7, "s3"))

    def test_margin_grid(self):
        self.assertEqual(D.margin_of(Fraction(1)), 1)
        self.assertEqual(D.margin_of(Fraction(5, 4)), Fraction(5, 4))
        self.assertEqual(D.margin_of(Fraction(14, 11)), Fraction(3, 2))
        self.assertEqual(D.margin_of(Fraction(9, 8) + Fraction(1, 10 ** 9)), Fraction(5, 4))
        self.assertEqual(D.margin_of(Fraction(2)), 2)
        self.assertIsNone(D.margin_of(Fraction(2) + Fraction(1, 10 ** 9)))
        self.assertEqual(D.margin_of(Fraction(1, 2)), 1)

    def test_rule_table_and_prediction(self):
        _, summ = D.d2(self.L, self.C, self.prompts, LAYERS, NH)
        d1 = D.d1(self.L, self.C, self.P, self.prompts, LAYERS, NH, 4)
        m = dict(q=Fraction(1), k=Fraction(1), v=Fraction(1))
        tab = D.rule_table(self.L, m, 2047, 4095, LAYERS)
        # mx_v 6 -> E_v 9 at 4,095 (6 * 512 = 3072; 6 * 1024 > 4095): one bit more than E 8
        self.assertEqual([tab[l]["Ev"] for l in LAYERS], [9, 7, 6, 8])
        self.assertEqual((tab[3]["Eq"], tab[3]["Ek"], tab[3]["sh"]), (11, 7, 10))
        # one value bit gained, no q/k bit lost: prediction = median / rho_v_min = median / 2
        self.assertAlmostEqual(D.predict(d1[11], tab[11], summ), d1[11]["median"] / 2.0, places=12)
        # margin 2 on v takes the bit back: prediction = median
        tab2 = D.rule_table(self.L, dict(q=Fraction(1), k=Fraction(1), v=Fraction(2)), 2047, 4095, LAYERS)
        self.assertEqual(tab2[11]["Ev"], 5)
        self.assertAlmostEqual(D.predict(d1[11], tab2[11], summ), d1[11]["median"], places=12)
        # q clamp 1,665 with margin 3/2 loses one q bit (0.5 * 1.5 * 2^11 = 1536 fits; no loss); with margin 2: 2048 > 1665
        tab3 = D.rule_table(self.L, dict(q=Fraction(2), k=Fraction(1), v=Fraction(1)), 1665, 4095, LAYERS)
        self.assertEqual(tab3[11]["Eq"], 10)
        self.assertAlmostEqual(D.predict(d1[11], tab3[11], summ), d1[11]["median"] * 1.25 / 2.0, places=12)
        # a lost k bit with no k-only layer: prediction not available
        self.assertIsNone(D.predict(d1[11], dict(Eq=11, Ek=5, Ev=6), summ))
        # a lost v bit uses rho_v_max
        self.assertAlmostEqual(D.predict(d1[11], dict(Eq=11, Ek=6, Ev=4), summ), d1[11]["median"] * 2.0, places=12)

    def test_check_206_arithmetic(self):
        loc = Path(self.tmp.name) / "loc.json"
        loc.write_text(json.dumps(dict(clamped_entries=[
            dict(arm="C2047", layer=3, prompt="x", tensor="v", head=1, max_abs_rne=2300),
            dict(arm="C1665", layer=7, prompt="y", tensor="q", head=2, max_abs_rne=1700)])))
        tabs = {"narrow-1665": {3: dict(Eq=11, Ek=7, Ev=9), 7: dict(Eq=10, Ek=7, Ev=7)},
                "wide33": {3: dict(Eq=11, Ek=7, Ev=8), 7: dict(Eq=9, Ek=7, Ev=7)}}
        rows = D.check_206(loc, self.L, tabs)
        # v at E 8 -> 9: 4600 +- 1 against 4,095: does not fit. At E 8 -> 8: 2300 +- 0.5 against 4,095: fits.
        self.assertFalse(rows[0]["covered"]["narrow-1665"]["fits"])
        self.assertTrue(rows[0]["covered"]["wide33"]["fits"])
        # q at C1665's E 10 -> 10: 1700 against 1,665 no; -> 9 at clamp 2,047: 850 fits
        self.assertFalse(rows[1]["covered"]["narrow-1665"]["fits"])
        self.assertTrue(rows[1]["covered"]["wide33"]["fits"])

    def test_run_refuses_partial_prompt_set(self):
        loc = Path(self.tmp.name) / "loc.json"
        loc.write_text(json.dumps(dict(clamped_entries=[])))
        # run() validates against the registered 10 prompts and 24 heads through load()'s defaults, so the
        # synthetic 3-prompt set must be refused there: the registered run cannot silently take a partial set.
        with self.assertRaises(D.RecordError):
            D.run(self.dir, loc, LAYERS)


class Refusals(unittest.TestCase):
    def _load(self, mut):
        tmp = tempfile.TemporaryDirectory()
        try:
            return D.load(make(tmp.name, mut), LAYERS, len(PROMPTS), NH)
        finally:
            tmp.cleanup()

    def test_duplicate_cell(self):
        with self.assertRaises(D.RecordError):
            self._load(lambda lay, cells, rows: cells.append(dict(cells[0])))

    def test_missing_cell(self):
        with self.assertRaises(D.RecordError):
            self._load(lambda lay, cells, rows: cells.pop())

    def test_head_out_of_range(self):
        def mut(lay, cells, rows):
            cells[0]["head"] = 24
        with self.assertRaises(D.RecordError):
            self._load(mut)

    def test_missing_layer(self):
        with self.assertRaises(D.RecordError):
            self._load(lambda lay, cells, rows: lay.pop())

    def test_wrong_clamp(self):
        def mut(lay, cells, rows):
            lay[0]["clamp"] = 1665
        with self.assertRaises(D.RecordError):
            self._load(mut)

    def test_missing_prompt_row(self):
        with self.assertRaises(D.RecordError):
            self._load(lambda lay, cells, rows: rows.pop())

    def test_nonpositive_rel(self):
        def mut(lay, cells, rows):
            cells[5]["rel_y"] = 0.0
        with self.assertRaises(D.RecordError):
            self._load(mut)

    def test_unexpected_arm(self):
        def mut(lay, cells, rows):
            lay[0]["arm"] = "C9999"
        with self.assertRaises(D.RecordError):
            self._load(mut)


if __name__ == "__main__":
    receipt = sys.argv.pop(1) if len(sys.argv) > 1 and sys.argv[1].endswith(".json") else None
    t0 = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    res = unittest.TextTestRunner(verbosity=1).run(suite)
    if receipt:
        dst = Path(receipt)
        if dst.exists():
            sys.exit("REFUSED: %s exists (run files are written once)" % dst.name)
        dst.write_text(json.dumps(dict(t_start=t0, suite="test_describe.py", tests=res.testsRun,
                                       failures=len(res.failures), errors=len(res.errors),
                                       ok=res.wasSuccessful()), indent=1) + "\n")
    sys.exit(0 if res.wasSuccessful() else 1)
