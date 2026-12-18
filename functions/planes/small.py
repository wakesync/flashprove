# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Long requests in the schedule of functions/ints/small.py, which plans them with --spread."""

from pathlib import Path

from functions.ints.small import SmallLlama, by_card
from functions.planes.as_text import whole_lineup
from functions.planes.long import Long
from functions.planes.spread import Spread
from functions.planes.earlier import Global
from functions.planes.whole import Scores, Whole
from plan.audit import audit

UP_TO_64K, TAPED = dict(work=11, apart=False), dict(together=False, keeps=4)
BY_LENGTH = {
    2**13: UP_TO_64K | dict(byte_price=36_000),
    2**14: UP_TO_64K | TAPED | dict(byte_price=17_500),
    2**15: UP_TO_64K | TAPED | dict(byte_price=22_500),
    2**16: UP_TO_64K | TAPED | dict(byte_price=41_000),
    2**17: TAPED | dict(byte_price=50_000, position_bits=109, work=11, lanes_work=18, apart=False),
    2**18: dict(byte_price=400_000, room=76.5, position_bits=111, work=12, lanes_work=18),
}  # from 16K for 12, 6, 3 and 1 slots; files stay under 2^26 bytes
FOR_ALL = dict(
    frugal=True,
    widest_rider=264,
    matrices=2,
    reuse=True,
    away=True,
    room=78,
    rooms=(33e9, 51e9, 60e9, 52e9),  # They load under --room 80.
    index_list=[
        (2097152, 16, 23, 2),
        (8388608, 32, 24, 2),
        (16777216, 64, 24, 2),
        (21143552, 64, 25, 2),
        (26632192, 64, 25, 2),
        (33554432, 64, 25, 2),
    ],
)
# The longest room has so many ticks that their errors would add up too far without more work.
LONGEST = dict(places=40_000_000, room=74, work=13, lanes_work=19, byte_price=200_000)
WHOLE_BY_LENGTH = {2**17: dict(byte_price=60_000), 2**18: LONGEST}
WHOLE = dict(index_list=[*FOR_ALL["index_list"], (44793856, 64, 26, 2)])


class SmallLong(Long, SmallLlama):
    pass


class SmallWhole(Whole, Global, Spread, Scores, SmallLong):
    planes = 43  # of a score at most, for the cut into pieces


def packed_sizes(program, folder, least=2**28, share=0.63):
    """A card's bytes of each large file after pack.py, as far as they are known."""
    sizes = {}
    for line in (
        line
        for line in program.lines
        if line.fields.get("name") == "fetch" and line.writes[0].each and line.writes[0].n >= least
    ):
        path, own = (folder / (file := line.fields["args"]["file"])).resolve(), line.writes[0].n * line.writes[0].digits
        if "routed" in file:
            sizes[file] = (
                form.stat().st_size // program.cards
                if (form := Path(f"{path}.packed")).exists()
                else own if any(path.parent.glob("*.packed")) else round(share * own)
            )
    return sizes


def refusal(settings, o):
    """Why long requests of this kind aren't planned, if they aren't."""
    if "chunk" not in settings:
        return "--spread takes the settings of functions.ints.cells with the word joined, and these are for short requests"
    if settings["shape"]["key_heads"] % o.cards:
        return f"the {settings['shape']['key_heads']} key heads don't divide among {o.cards} cards"
    if o.packed or o.nested or o.rows:
        return "long requests don't share slots: leave out --packed, --nested and --rows"
    chunk, length = settings["chunk"], o.cards * o.positions
    if length not in (lengths := [chunk // 8 << i for i in range(9)]):
        return f"a slot holds {', '.join(map(str, lengths))} tokens, and cards x positions is {length}"
    if length <= chunk:
        return "these requests lie on all cards only past a chunk"
    if length // chunk >= len(settings["warmth"]):
        return f"these settings serve requests of under {len(settings['warmth']) * chunk} tokens"
    if o.slots > (most := 24_576 // o.positions if length < 16 * chunk else 1):
        return f"with requests of {length} tokens, --slots is at most {most}"


def chosen(o):
    length = o.cards * o.positions
    own = {"closing_masks": 4096} if length > 2**14 else {}
    own |= {"at_once": 2**15 // o.positions, "twice": o.slots * o.positions > (30_000 if o.positions > 4096 else 2**15)}
    whole = {} if o.toy else WHOLE | WHOLE_BY_LENGTH.get(length, {})
    return FOR_ALL | own | next(more for most, more in BY_LENGTH.items() if length <= most) | whole


def line_up(F, settings, o, model):
    if not F.engine.settings.moves:
        return
    short = SmallLlama(settings, o.cards, o.cards, 32, plan=False, toy=o.toy, group=o.group)  # The layout's lines are its.
    F.laid_like = {w.name: by_card(w, o.cards) for commitment in short.F.commitments for w in commitment.values()}
    F.lineup = whole_lineup(settings, model, o.cards)


def sample(settings, cards, toy):
    """For functions/ints/outcomes.py: a room of two chunks, and the words that WHOLE.md argues."""
    return (
        SmallWhole(settings, cards, 1, 2 * settings["chunk"] // cards, plan=False, toy=toy).named(),
        r".*/(heads\.top|tops\.(hot|dead|over))",
    )


def write_own(F, o):
    """Returns whether the file fails its audit."""
    F.program.write_own(
        o.out / "proof.jsonl", packed_sizes(F.program, o.weights) if o.cards * o.positions <= 2**15 else None
    )
    print("own file:", report := audit(o.out / "proof.jsonl.own"))
    return "FAILS" in report
