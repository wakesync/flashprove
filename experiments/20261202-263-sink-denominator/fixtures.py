"""Frozen synthetic fixtures for experiment 20261202-263-sink-denominator (issue #263).

Standard library only. A fixture is a dict:
  id, group, profile ('DS' or 'INK'), dv, values (list of key value vectors, Q12 ints),
  rows: list of {logits: [Q8 ints per key], mask: [0/1 per key], sink: Q8 int}
  anchors (optional): list of hand values per row (list per coordinate) for anchor fixtures.
DS fixtures use one sink for every row; INK fixtures one sink per row.
Lengths are synthetic key counts, not DeepSeek compressed attention.
"""
import random

LOGIT_MIN, LOGIT_MAX = -2048, 2048
VALUE_MIN, VALUE_MAX = -4096, 4096

DS_SEEDS = [26301, 26302, 26303, 26304, 26305]
INK_SEEDS = [26311, 26312, 26313, 26314, 26315]
DEBUG_SEED = 99001


def _fx(fid, group, profile, dv, values, rows, anchors=None):
    f = {"id": fid, "group": group, "profile": profile, "dv": dv, "values": values, "rows": rows}
    if anchors is not None:
        f["anchors"] = anchors
    return f


def _row(logits, mask, sink):
    return {"logits": list(logits), "mask": list(mask), "sink": sink}


def _sinks(profile, ds_sink, ink_sinks):
    if profile == "DS":
        return [ds_sink] * len(ink_sinks)
    return list(ink_sinks)


def anchors(profile):
    out = []
    # A1: one real key tied with the sink, value 1 -> 1/2.
    out.append(_fx("A1", "anchors", profile, 1, [[4096]], [_row([0], [1], 0)], anchors=[[2048]]))
    # A2: three real keys tied with the sink -> (1 + 1 - 1) / 4 = 1/4.
    out.append(_fx("A2", "anchors", profile, 1, [[4096], [4096], [-4096]],
                   [_row([0, 0, 0], [1, 1, 1], 0)], anchors=[[1024]]))
    # A3: masked large logit; (3072 - 1024) / 3 in Q12 = 682.67 -> 683 (real 1/6).
    out.append(_fx("A3", "anchors", profile, 1, [[3072], [-1024], [4096]],
                   [_row([0, 0, 2048], [1, 1, 0], 0)], anchors=[[683]]))
    return out


def handwritten(profile):
    out = []
    # F1 zero-logit ties, 1, 2, 5, 8 legal keys (rest masked at logit 1000).
    v1 = [[4096, -4096], [1000, -3000], [-2048, 77], [333, 4000], [-4096, -1],
          [2500, 2500], [-17, 1234], [4000, -4000]]
    s1 = _sinks(profile, 0, [0, 0, 512, -512])
    rows = []
    for i, n in enumerate([1, 2, 5, 8]):
        logits = [0] * n + [1000] * (8 - n)
        mask = [1] * n + [0] * (8 - n)
        rows.append(_row(logits, mask, s1[i]))
    out.append(_fx("F1", "F1", profile, 2, v1, rows))

    # F2 dominant sink.
    v2 = [[4096, 100], [-2000, 3000], [1500, -4096], [-300, -300], [4000, 1], [-4096, 2222]]
    s2 = _sinks(profile, 2048, [2048, 1024])
    out.append(_fx("F2", "F2", profile, 2, v2, [
        _row([-400, -123, 0, 77, 256, 400], [1] * 6, s2[0]),
        _row([-5, 0, 3, -2, 1, 4], [1] * 6, s2[1]),
    ]))

    # F3 weak sink.
    v3 = [[1234, -4096], [4096, 4096], [-777, 12], [-4096, 3500], [9, -9]]
    s3 = _sinks(profile, -2048, [-2048, -1500])
    out.append(_fx("F3", "F3", profile, 2, v3, [
        _row([0, 100, 256, 512, 37], [1] * 5, s3[0]),
        _row([512, 512, 0, -1, 3], [1] * 5, s3[1]),
    ]))

    # F4 cancelling signed values.
    v4 = [[3000, -100], [-3000, 100], [1234, 4096], [-1234, -4096], [5, -7]]
    s4 = _sinks(profile, -100, [-100, 250])
    out.append(_fx("F4", "F4", profile, 2, v4, [
        _row([300, 300, -50, -50, 10], [1] * 5, s4[0]),
        _row([0, 0, 0, 0, -2000], [1] * 5, s4[1]),
    ]))

    # F5 masked large logit.
    v5 = [[4096], [1000], [-2000], [3000], [-500]]
    s5 = _sinks(profile, 100, [100, -800])
    out.append(_fx("F5", "F5", profile, 1, v5, [
        _row([2048, 0, -10, -300, -1], [0, 1, 1, 1, 1], s5[0]),
        _row([2048, 0, -10, -300, -1], [0, 1, 0, 1, 1], s5[1]),
    ]))

    # F6 asymmetric sequence: same keys, sinks vary by row (INK).
    v6 = [[4096, -2500], [-1000, 4000], [2500, 0], [-4096, -4096], [700, 1300]]
    s6 = _sinks(profile, 600, [-2048, 1500, 0, 2048])
    logits6 = [200, -100, 50, 0, -300]
    out.append(_fx("F6", "F6", profile, 2, v6, [_row(logits6, [1] * 5, s) for s in s6]))
    return out


def bank(profile, n):
    sinks = [2048, 2048] if profile == "DS" else [2048, 2000]
    edge = [sinks[0] - 3017] * n
    spread = [sinks[1] - (2700 + (37 * j) % 601) for j in range(n)]
    values = [[4096] for _ in range(n)]
    return _fx("BANK-%d" % n, "BANK-%d" % n, profile, 1, values, [
        _row(edge, [1] * n, sinks[0]),
        _row(spread, [1] * n, sinks[1]),
    ])


def mixed(profile, seed, fid=None):
    """4 rows, 64 keys, dv 4. Draw order: values (key-major), DS sink (DS only),
    then per row: INK sink (INK only), 64 logits, 64 mask draws (masked if random() < 0.2)."""
    rng = random.Random(seed)
    nk, dv, nr = 64, 4, 4
    values = [[rng.randint(VALUE_MIN, VALUE_MAX) for _ in range(dv)] for _ in range(nk)]
    ds_sink = rng.randint(LOGIT_MIN, LOGIT_MAX) if profile == "DS" else None
    rows = []
    for _ in range(nr):
        sink = ds_sink if profile == "DS" else rng.randint(LOGIT_MIN, LOGIT_MAX)
        logits = [rng.randint(LOGIT_MIN, LOGIT_MAX) for _ in range(nk)]
        mask = [0 if rng.random() < 0.2 else 1 for _ in range(nk)]
        rows.append(_row(logits, mask, sink))
    return _fx(fid or ("MIX-%d" % seed), "MIX", profile, dv, values, rows)


def registered():
    out = []
    for profile, seeds in (("DS", DS_SEEDS), ("INK", INK_SEEDS)):
        out += anchors(profile)
        out += handwritten(profile)
        out.append(bank(profile, 128))
        out.append(bank(profile, 1024))
        out += [mixed(profile, s) for s in seeds]
    return out


def debug():
    """NOT registered. Used only to debug code before run 1."""
    return [mixed("DS", DEBUG_SEED, "DEBUG-DS"), mixed("INK", DEBUG_SEED, "DEBUG-INK")]


def check_ranges(fixtures):
    for f in fixtures:
        nk = len(f["values"])
        for v in f["values"]:
            assert len(v) == f["dv"]
            assert all(VALUE_MIN <= x <= VALUE_MAX for x in v), f["id"]
        sinks = set()
        for r in f["rows"]:
            assert len(r["logits"]) == nk and len(r["mask"]) == nk, f["id"]
            assert all(LOGIT_MIN <= x <= LOGIT_MAX for x in r["logits"]), f["id"]
            assert LOGIT_MIN <= r["sink"] <= LOGIT_MAX, f["id"]
            assert set(r["mask"]) <= {0, 1}
            sinks.add(r["sink"])
        if f["profile"] == "DS":
            assert len(sinks) == 1, f["id"]
    return True
