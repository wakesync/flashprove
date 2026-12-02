"""Unit tests on helper functions, with inputs NOT in the registered fixture set.
Run: python3 -m unittest test_helpers (from this directory)."""
import os
import sys
import unittest
from decimal import Decimal, localcontext

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import candidate  # noqa: E402
import oracle  # noqa: E402
import fixtures  # noqa: E402


class T(unittest.TestCase):
    def test_rhe_div(self):
        self.assertEqual(candidate.rhe_div(5, 2), 2)   # 2.5 -> 2
        self.assertEqual(candidate.rhe_div(7, 2), 4)   # 3.5 -> 4
        self.assertEqual(candidate.rhe_div(-5, 2), -2)  # -2.5 -> -2
        self.assertEqual(candidate.rhe_div(-7, 2), -4)  # -3.5 -> -4
        self.assertEqual(candidate.rhe_div(-8, 3), -3)  # -2.67 -> -3
        self.assertEqual(candidate.rhe_div(8, 3), 3)
        self.assertEqual(candidate.rhe_div(0, 9), 0)

    def test_width(self):
        w = candidate.width_check()
        self.assertTrue(w["ok"])
        self.assertEqual(w["n_bound"], 2 ** 38)

    def test_oracle_two_keys(self):
        # keys L=256 and 0 (e and 1), values 1 and 0, sink at -inf-ish not used: sink 0 value 0.
        o = oracle.oracle_row([256, 0], [1, 1], [[4096], [0]], 1, 0, 50)
        with localcontext() as ctx:
            ctx.prec = 60
            e = Decimal(1).exp()
            self.assertLess(abs(o[0] - e / (e + 2)), Decimal("1e-45"))

    def test_rule_small(self):
        table = [65536, 65280, 65025]  # only entries 0..2 used below (not the real table)
        y, den, m, _ = candidate.rule_row(table, [7, 6], [1, 1], [[100], [-100]], 1, 5)
        self.assertEqual(m, 7)
        self.assertEqual(den, 65536 + 65280 + 65025)
        self.assertEqual(y[0], candidate.rhe_div(100 * 65536 - 100 * 65280, den))
        y1, den1, _, _ = candidate.rule_row(table, [7, 6], [1, 1], [[100], [-100]], 1, 5, variant="C1")
        self.assertEqual(den1, 65536 + 65280)
        y2, _, _, _ = candidate.rule_row(table, [7, 6], [1, 1], [[100], [-100]], 1, 5, variant="C2")
        self.assertEqual(y2[0], candidate.rhe_div(100 * 65536 - 100 * 65280 + 100 * 65025, den))
        y3, den3, m3, _ = candidate.rule_row(table, [7, 6], [1, 1], [[100], [-100]], 1, 5,
                                             variant="C3", stale_sink=7)
        self.assertEqual(den3, 65536 + 65280 + 65536)

    def test_debug_fixture_ranges(self):
        self.assertTrue(fixtures.check_ranges(fixtures.debug()))


if __name__ == "__main__":
    unittest.main()
