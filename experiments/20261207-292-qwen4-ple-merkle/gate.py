"""Full acceptance gate for #292 (amendment A3). Uses implementation B only.

A transcript is accepted iff BOTH sections pass:

  targets  its 128 entries carry exactly B's own computed indices, in order, each
           opening verifies against the verifier-held root, and its caches equal B's.
  loader   it is exactly the two registered shard-boundary rows, in this order and
           with these identities, each authenticated by its opening:
               slot 0: index 1250027 -> (part 0, row 1250027), last row of part 0
               slot 1: index 1250028 -> (part 1, row 0),       first row of part 1
           A missing section, a missing, extra, duplicated, reordered or substituted
           index, or a mislabelled (part, row) is refused before that slot is hashed.

There is no loader-optional path. Partial checks (targets only, loader rows only)
are diagnostics, not gates; run.py reports them under "diagnostics".
"""
import reader_fixed as B

# Frozen in PREREG.md ("Loader controls"); the gate never takes them from the transcript.
LOADER_EXPECTED = ((1250027, 0, 1250027), (1250028, 1, 0))


def check_targets(fx, root, tokens, tr):
    k = tr["mode"]
    chunks = [tokens] if k is None else [tokens[:k], tokens[k:]]
    state = B.initial_state(fx, None)
    want_rows, want_caches = [], []
    for c in chunks:
        r, state = B.addresses(fx, c, state)
        want_rows += r
        want_caches.append(B.cache_list(state))
    want = [g for pos in want_rows for g in pos]
    if len(tr["entries"]) != len(want):
        raise B.Refused("entry count")
    for e, g in zip(tr["entries"], want):
        if e["index"] != g:
            raise B.Refused("index %d != computed %d" % (e["index"], g))
        if e["row"] is None:
            raise B.Refused("missing row")
        B.verify_opening(root, fx.used, e["index"], e["row"], e["path"])
    if [list(c) for c in tr["caches"]] != want_caches:
        raise B.Refused("cache mismatch")


def check_loader(fx, root, loader):
    if loader is None:
        raise B.Refused("loader: section missing")
    if len(loader) != len(LOADER_EXPECTED):
        raise B.Refused("loader: %d entries, expected %d" % (len(loader), len(LOADER_EXPECTED)))
    for slot, (e, (g, part, row)) in enumerate(zip(loader, LOADER_EXPECTED)):
        if type(e.get("index")) is not int or e["index"] != g:
            raise B.Refused("loader: slot %d index %r != expected %d" % (slot, e.get("index"), g))
        if (e.get("part"), e.get("row_in_part")) != (part, row):
            raise B.Refused("loader: slot %d identity (%r, %r) != expected (%d, %d)"
                            % (slot, e.get("part"), e.get("row_in_part"), part, row))
        resolved = tuple(fx.locate(g))
        if resolved != (part, row):
            raise B.Refused("loader: reader resolves %d to %r, expected (%d, %d)" % (g, resolved, part, row))
        if e.get("row") is None:
            raise B.Refused("loader: slot %d missing row" % slot)
        B.verify_opening(root, fx.used, g, e["row"], e["path"])


def gate(fx, root, tokens, tr, loader):
    """Full gate: targets and the exact loader-boundary section are both required."""
    check_targets(fx, root, tokens, tr)
    check_loader(fx, root, loader)
    return True
