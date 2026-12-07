"""Negative-control tests for the A3 full gate's loader-boundary section (#292).

Run from this directory: python3 -B test_gate.py -v
Every substitute row below carries a valid opening against the held root, so a
refusal can only come from the exact-identity check, not from hashing.
"""
import json
import os
import unittest

import gate as G
import reader_fixed as B
import ref_flat as A

HERE = os.path.dirname(os.path.abspath(__file__))


def setUpModule():
    global FX, ROOT, TABLE, LV, BASE
    with open(os.path.join(HERE, "runs", "fixture.bin"), "rb") as f:
        FX = B.Fixture(f.read())
    with open(os.path.join(HERE, "runs", "root.json")) as f:
        ROOT = bytes.fromhex(json.load(f)["root_sha256_hex"])
    _, _, TABLE, LV = A.build()
    rows, caches = A.run_mode(None)
    BASE = {"mode": None, "caches": caches,
            "entries": [{"index": g, "row": TABLE[g], "path": A.opening(LV, g)} for pos in rows for g in pos]}


def entry(g, part=None, row_in_part=None):
    p, r = A.part_of(g)
    return {"index": g, "part": p if part is None else part, "row_in_part": r if row_in_part is None else row_in_part,
            "row": TABLE[g], "path": A.opening(LV, g)}


class LoaderIdentity(unittest.TestCase):
    def accept(self, loader):
        return G.gate(FX, ROOT, A.TOKENS, BASE, loader)

    def refuse(self, loader, needle="loader:"):
        with self.assertRaises(B.Refused) as cm:
            self.accept(loader)
        self.assertIn(needle, str(cm.exception))

    def test_expected_identities_are_frozen(self):
        self.assertEqual(G.LOADER_EXPECTED, ((1250027, 0, 1250027), (1250028, 1, 0)))
        self.assertEqual(tuple(FX.locate(1250027)), (0, 1250027))
        self.assertEqual(tuple(FX.locate(1250028)), (1, 0))

    def test_honest_section_accepted(self):
        self.assertTrue(self.accept([entry(1250027), entry(1250028)]))

    def test_substitutes_are_authentic_rows(self):
        # precondition: each substitute would pass its own opening, so only identity can refuse it
        for g in (A.LAST_USED, BASE["entries"][0]["index"]):
            self.assertTrue(B.verify_opening(ROOT, FX.used, g, TABLE[g], A.opening(LV, g)))

    def test_missing_section(self):
        self.refuse(None)
        self.refuse([])

    def test_omit_part0_boundary_row(self):
        self.refuse([entry(1250028)])

    def test_omit_part1_boundary_row(self):
        self.refuse([entry(1250027)])

    def test_duplicates(self):
        self.refuse([entry(1250027), entry(1250027)])
        self.refuse([entry(1250028), entry(1250028)])

    def test_reordered(self):
        self.refuse([entry(1250028), entry(1250027)])

    def test_extra_row(self):
        self.refuse([entry(1250027), entry(1250028), entry(A.LAST_USED)])

    def test_substitute_other_valid_index_in_slot0(self):
        self.refuse([entry(A.LAST_USED), entry(1250028)])
        self.refuse([entry(A.LAST_USED, 0, 1250027), entry(1250028)])

    def test_substitute_other_valid_index_in_slot1(self):
        g = BASE["entries"][0]["index"]
        self.refuse([entry(1250027), entry(g)])
        self.refuse([entry(1250027), entry(g, 1, 0)])

    def test_wrong_identity_label(self):
        self.refuse([entry(1250027, 1, 0), entry(1250028)])
        self.refuse([entry(1250027), entry(1250028, 0, 1250028)])

    def test_non_int_index(self):
        e = entry(1250028)
        e["index"] = 1250028.0
        self.refuse([entry(1250027), e])

    def test_bit_flip_in_boundary_row_still_refused(self):
        e = entry(1250028)
        e["row"] = bytes([e["row"][0] ^ 1]) + e["row"][1:]
        self.refuse([entry(1250027), e], needle="root mismatch")

    def test_targets_still_required(self):
        tr = dict(BASE, entries=BASE["entries"][:-1])
        with self.assertRaises(B.Refused):
            G.gate(FX, ROOT, A.TOKENS, tr, [entry(1250027), entry(1250028)])


if __name__ == "__main__":
    unittest.main()
