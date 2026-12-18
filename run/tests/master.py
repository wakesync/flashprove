# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Setup goes on behind a finished master, with a stand-in for the prover, takes no program in an audited one's place, a copy and a site end within Lean's count, what the cards can't prove is refused, a provider's table has no hidden words, and sites under other labels share no commitment: python3 run/tests/master.py"""

import sys
import tempfile
from contextlib import suppress
from pathlib import Path
from types import SimpleNamespace

sys.path[0] = str(Path(__file__).resolve().parents[2])
from functions.exact.rules import WIDE
from run import member, rooms, setup, shift

calls, breaks = [], ["setup"]


def prove(name, proof, folder):
    calls.append(name)
    (folder / "key").write_bytes(bytes(32) + b"marked")
    if name in breaks:
        sys.exit(breaks.pop())


def ends():
    try:
        return setup.step(setup.keep, private / "keep") or True
    except SystemExit:
        return False


with tempfile.TemporaryDirectory() as top:
    (private := Path(top, "private")).mkdir()
    (private / "done").mkdir(), (plan := private / "master.jsonl").write_text("a")
    vars(setup).update(
        private=private,
        toy=False,
        plain=False,
        o=SimpleNamespace(beside=None, share=None, published=False, site=Path(top)),
        prove=prove,
        together=int,
        tested=lambda: None,
        program=lambda *_: plan,
    )
    assert not ends() and not ends(), "the broken copy waits for a person"
    (private / "keep/key").unlink(), plan.write_text("b")
    assert not ends(), "another plan"
    plan.write_text("a"), (private / "keep/master/key").write_bytes(bytes(40))
    assert not ends(), "a key without a mark"
    (private / "keep/master/key").write_bytes(bytes(32) + b"marked")
    assert ends() and calls == ["master", "setup", "setup", "guard.master", "guard.setup"]
    for name in "0/guard.jsonl", "own", "0/ranges.jsonl", "master.jsonl", "0/master.jsonl", "0/setup.jsonl.own":
        (plan := Path(tempfile.mkdtemp(dir=top)).resolve()).joinpath("0").mkdir()
        [(plan / x).write_text("{}") for x in ("0/setup.jsonl", "setup.jsonl", "ranges.jsonl")]
        (plan / name).write_text("[]")
        vars(setup).update(o=SimpleNamespace(plan=plan), of_class=False, toy=True)
        try:
            assert setup.taken() and "guard" in name, "a program that no audit reads"
        except SystemExit:
            assert "guard" not in name
    (plan / name).unlink(), (plan / ".scratch").touch()
    try:
        assert setup.trusted(plan, False) is None, "a handed plan"
    except SystemExit as why:
        assert "planned here" in str(why)
    vars(setup).update(room=SimpleNamespace(verifier=lambda _: (0, plan / "0/x")), public=plan, whole=plan, pinned=lambda _: {})
    for code, last in (0, "PASSED"), (3, "NO VERDICT: the verifier lacks programs for x"), (3, "NO VERDICT: no room"), (-9, ""):
        setup.asked, goes = lambda *_: SimpleNamespace(returncode=code, stdout=last), False
        with suppress(SystemExit):
            goes = not setup.as_clients(Path(tempfile.mkdtemp(dir=top)))
        assert goes == (not code or "lacks" in last), "commit proofs leave without a verdict"
    from run.long import setup as sets

    own = SimpleNamespace(bounded=int, scored=setup.scored, kind="twelve", uncache=calls.append)
    vars(sets).update(o=SimpleNamespace(ahead=False, checkpoint="x", converted="y"), toy=False, private=private, steps=own)
    sets.step = lambda _, place: (private / "done" / place.name).touch()
    assert [sets.score() or calls.count("x") for _ in "12"] == [1, 1], "the checkpoint leaves the cache once, behind the score"
    for bare, beside in (False, "2.6"), (True, 0):
        vars(sets).update(site={"plain": False}, private=private, bare=bare, steps=SimpleNamespace(run=lambda *x, **_: calls.append(x)))
        sets.fitted(SimpleNamespace(path=plan / "setup.jsonl", long=False, ahead="1k."), 1, plan / "fitted")
        assert calls[-2][calls[-2].index("--beside") + 1] == beside and "--beside" not in calls[-1], "vLLM doesn't sleep beside bf16"
    (private / "apart").mkdir(), (private / "programs/0").mkdir(parents=True)
    site = SimpleNamespace(private=private, site={"toy": False}, tails=2**20, t=56)
    for name, t, counted in ("", 0, 18651), ("twin", 110, 9492):  # by Lean
        (private / f"programs/0/{name}.jsonl").write_text(
            f'{{"plan":"a"}}\n{{"op":"open","keep":"a","stack":"weights","tails":{2**20},"t":{t}}}\n'
        )
        name and (private / f"apart/{name}.proof").touch()
        assert (shift.Site.usable(site) - 4096) // 56 == counted
    site = shift.Site.__new__(shift.Site)
    vars(site).update(private=private, first=private / "keep", tails=2**20, t=54, room=SimpleNamespace(shape=site))
    vars(setup).update(o=SimpleNamespace(beside=top, share=None, same_copy=False), earlier=private, private=plan, header=lambda _: {"safeguard": ""}, rooted=bool)
    (private / "done/checked").touch()
    setup.setup, site.judge, sites = None, 0, private / "keep/master/sites"
    small = "".join(f"{x} 9\n" for x in range(15))
    for tried, listed, more, left, joins in (
        (40, "", "", 0, True),
        (41, "", "", None, True),
        (861, f"first {2**24}", "", 0, False),
        (862, f"first {2**24}", "", None, False),
        (213, f"first {2**22}", "apart/root", 0, False),
        (41, f"first {2**24}", "judge", None, False),
        (0, f"a {2**22 * 3 // 5}", "", 40, True),
        (0, f"a {2**22 * 3 // 5 + 9}", "", 40, False),
        (0, small, "", 40, False),
    ):  # Shares are fixed, and a site joins only where one is left.
        sites.with_name("tried").write_text("." * tried), sites.write_text(listed), more and (private / more).touch()
        found = [None, False]
        with suppress(shift.Spent):
            found[0] = site.share()
        with suppress(SystemExit):
            found[1] = not setup.share(False)
        assert found == [left, joins], (tried, found)
        vars(setup.o).update(same_copy=True, judge=None)  # It takes no share, but a place.
        with suppress(SystemExit):
            found[1] = None
            found[1] = not setup.share(False)
        setup.o.same_copy = False
        assert bool(found[1]) == (str(2**24) not in listed and listed != small), (tried, listed)
        more and (private / more).unlink()
    sites.write_text(""), sites.with_name("tried").write_text("." * 37), sites.with_name("least").write_text("50")
    assert site.share() == 0, "links count at the least t of those that share them"
    (own := plan / "layer3/super").mkdir(parents=True)
    for grades, down, fits in ([0, 16], [127, 129, 7, 249], True), ([17], [0, 0], False), ([255], [0, 0], False), ([1], [128, 8], False), ([1], [128, 249], False):
        (own / "grade").write_bytes(bytes(grades)), (own / "shared_down").write_bytes(bytes(down))
        assert fits != bool(member.unserved(plan, WIDE)), "grades of 0 to 16, and entries up to 1,919"
    rooms.shown_only({"a": (row := {"record": {"slots": 1}, "tape": "1 2 3 4 5"})})
    (plan / "rooms.json").write_text('{"a": {"toy": true}}')
    odd = {"words": []}, {"set": {}}, {"toy": -1}, {"tape": "x"}, {"record": {"nested": True}}, {"record": {"slots": "1"}}
    for call, given in (
        *((rooms.shown_only, {"a": row | x}) for x in odd),
        (rooms.shown_only, {"a": row, "b": row | {"toy": True}}),
        (rooms.toys_only, plan),
    ):
        with suppress(SystemExit):
            assert call(given), given
    vars(setup).update(header=lambda x: {"model": "", "written": x and x.read_text() or None}, program=lambda *_: None, share=int)
    vars(setup.o).update(plan=plan, guard=True, ahead=False)
    for old, new in ("", ""), ("a", "a"), ("", "a"), ("a", ""), ("a", "b"):
        (private / "programs/ranges.jsonl.thin").write_text(old), (plan / "ranges.jsonl.thin").write_text(new)
        stands = None
        with suppress(SystemExit):
            stands = setup.beside()
        assert bool(stands) == (old == new), "a commitment keeps its label"
print("ok")
