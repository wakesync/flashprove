"""One fresh process: checks 1-6 of PREREG.md (#292), full gate as amended by A3. Usage: run.py N

Writes runs/a3-run-N.json. The pre-A3 receipts (runs/run-1..5.json, runs/smoke-run-0.json) were
written by this file at commit 308810191c44 and are kept unchanged."""
import hashlib
import json
import os
import resource
import sys
import time
from datetime import datetime, timezone

import ref_flat as A
import reader_fixed as B
import gate as G

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = [None] + list(range(1, 8))


def vm_hwm_kib():
    with open("/proc/self/status") as f:
        for line in f:
            if line.startswith("VmHWM:"):
                return int(line.split()[1])
    return None


def mode_name(k):
    return "one-shot" if k is None else "split_at=%d" % k


def load_root():
    with open(os.path.join(HERE, "runs", "root.json")) as f:
        return bytes.fromhex(json.load(f)["root_sha256_hex"])


# ---------- prover side (from A) ----------
def transcript(k, table, lv, eos=A.EOS, head_order="bigram_first", stale=False, read=None):
    rows, caches = A.run_mode(k, eos=eos, head_order=head_order, stale=stale)
    read = read or (lambda g: table.get(g))
    entries = []
    for pos in rows:
        for g in pos:
            entries.append({"index": g, "row": read(g), "path": A.opening(lv, g)})
    return {"mode": k, "entries": entries, "caches": caches}


def loader_entries(table, lv, read=None):
    read = read or (lambda g: table.get(g))
    return [loader_entry(table, lv, g, read) for g in A.LOADER_ROWS]


def loader_entry(table, lv, g, read=None):
    read = read or (lambda g: table.get(g))
    part, row_in_part = A.part_of(g)
    return {"index": g, "part": part, "row_in_part": row_in_part, "row": read(g), "path": A.opening(lv, g)}


# ---------- verifier gate (B only) ----------
def gate(fx, root, tr, loader):
    """A3 full gate (gate.py): targets plus the exact two loader-boundary rows, both required."""
    return G.gate(fx, root, A.TOKENS, tr, loader)


def legacy_gate(fx, root, tr, loader=None):
    """Pre-A3 gate, diagnostics only: authenticated each supplied loader tuple against its own index."""
    G.check_targets(fx, root, A.TOKENS, tr)
    for e in loader or []:
        B.verify_opening(root, fx.used, e["index"], e["row"], e["path"])
    return True


def outcome(fn):
    try:
        fn()
        return {"refused": False, "reason": None}
    except B.Refused as ex:
        return {"refused": True, "reason": str(ex)}


def main(run_id):
    t0 = time.time()
    start = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    rec = {"run": run_id, "checks": {}, "controls": {}, "diagnostics": {}}

    blob, root_a, table, lv = A.build()
    with open(os.path.join(HERE, "runs", "fixture.bin"), "rb") as f:
        committed = f.read()
    root = load_root()
    rec["fixture_identical_to_committed"] = blob == committed
    rec["fixture_bytes"] = len(committed)
    rec["fixture_sha256"] = hashlib.sha256(committed).hexdigest()
    rec["populated_rows"] = len(table)
    rec["payloads_distinct"] = len(set(table.values())) == len(table)
    fx = B.Fixture(committed)

    # 1 constants
    ok, derived = B.check_constants(fx)
    frozen = {"multipliers": [23703573157769, 20109073645365, 8052911324071], "used": 160003086,
              "padded": 160003584, "rows_per_part": 1250028}
    rec["checks"]["constants"] = {
        "b_matches_fixture": ok,
        "a_matches_frozen": (A.MULTS == frozen["multipliers"] and A.USED == frozen["used"]
                             and A.PADDED == frozen["padded"] and A.ROWS_PER_PART == frozen["rows_per_part"]),
        "a_equals_b": (A.MULTS == derived["multipliers"] and A.SIZES == derived["primes"]
                       and A.OFFSETS == derived["offsets"]),
        "primes": derived["primes"], "offsets": derived["offsets"], "multipliers": derived["multipliers"],
        "used": derived["used"], "padded": derived["padded"], "rows_per_part": fx.rpp,
    }

    # 2 agreement A vs B, all modes
    agree = {}
    one_shot_ids = None
    for k in MODES:
        rows_a, caches_a = A.run_mode(k)
        ids_a = [g for pos in rows_a for g in pos]
        chunks = [A.TOKENS] if k is None else [A.TOKENS[:k], A.TOKENS[k:]]
        st = B.initial_state(fx, None)
        ids_b, caches_b = [], []
        for c in chunks:
            r, st = B.addresses(fx, c, st)
            ids_b += [g for pos in r for g in pos]
            caches_b.append(B.cache_list(st))
        vec_a = [table[g] for g in ids_a]
        vec_b = [fx.read(g) for g in ids_b]
        if k is None:
            one_shot_ids = ids_a
        agree[mode_name(k)] = {
            "row_ids_equal": ids_a == ids_b, "n_ids": len(ids_a),
            "rows_equal": vec_a == vec_b,
            "caches_equal": [list(c) for c in caches_a] == caches_b, "caches": caches_b,
            "equals_one_shot": ids_a == one_shot_ids,
            "row_ids_sha256": hashlib.sha256(json.dumps(ids_a).encode()).hexdigest(),
            "rows_sha256": hashlib.sha256(b"".join(vec_b)).hexdigest(),
        }
    rec["checks"]["agreement"] = agree
    rec["one_shot_row_ids"] = [one_shot_ids[i * 16:(i + 1) * 16] for i in range(8)]
    rec["one_shot_parts"] = [[list(fx.locate(g)) for g in one_shot_ids[i * 16:(i + 1) * 16]] for i in range(8)]

    # 3 loader controls
    lc = {}
    for g, want in zip(A.LOADER_ROWS, [(0, 1250027), (1, 0)]):
        loc = fx.locate(g)
        res = outcome(lambda g=g: B.verify_opening(root, fx.used, g, fx.read(g), fx.openings[g]))
        lc[str(g)] = {"resolved": list(loc), "expected": list(want), "bytes_match_a": fx.read(g) == table[g],
                      "accepted": not res["refused"]}
    rec["checks"]["loader_controls"] = lc

    # 4 root + valid transcripts
    rec["checks"]["root"] = {"root_hex": root.hex(), "a_levels_equals_held": root_a == root,
                             "a_recursive_equals_held": A.root_recursive(table) == root}
    valid = {}
    for k in MODES:
        tr = transcript(k, table, lv)
        valid[mode_name(k)] = not outcome(lambda: gate(fx, root, tr, loader_entries(table, lv)))["refused"]
    # fixture-carried openings (B path only) for every target + last used row
    fx_open_ok = all(not outcome(lambda g=g: B.verify_opening(root, fx.used, g, fx.read(g), fx.openings[g]))["refused"]
                     for g in fx.openings if g < fx.used)
    rec["checks"]["valid_accepted"] = {"transcripts": valid, "fixture_openings_all_accepted": fx_open_ok,
                                       "fixture_openings_used": sum(1 for g in fx.openings if g < fx.used)}

    # 6 negative controls
    C = rec["controls"]
    L0 = loader_entries(table, lv)  # honest loader section; every target-side control carries it
    C["C1_wrong_eos_248046"] = {mode_name(k): outcome(lambda k=k: gate(fx, root, transcript(
        k, table, lv, eos=A.GEN_STOP, read=lambda g: table.get(g)), L0)) for k in MODES}
    C["C2_trigram_before_bigram"] = {mode_name(k): outcome(lambda k=k: gate(fx, root, transcript(
        k, table, lv, head_order="trigram_first"), L0)) for k in MODES}
    base0 = transcript(None, table, lv)
    for name, order in [("C3a_parts_0_1_swapped", "swap01"), ("C3b_lexicographic_shard_order", "lex")]:
        rd = (lambda g, order=order: table.get(A.alias(g, order)))
        # registered unit: one-shot transcript plus the two loader rows, all read through the wrong order,
        # judged by the full gate only
        C[name] = {"one-shot+loader": outcome(lambda: gate(fx, root, transcript(None, table, lv, read=rd),
                                                           loader_entries(table, lv, rd)))}
        # partial checks: information only, never a gate and never counted in the verdict
        rec["diagnostics"]["C3_partial_" + name] = {
            "targets_section_only": outcome(lambda: G.check_targets(fx, root, A.TOKENS,
                                                                    transcript(None, table, lv, read=rd))),
            "loader_section_only": outcome(lambda: G.check_loader(fx, root, loader_entries(table, lv, rd))),
            "targets_moved": sum(1 for e in base0["entries"] if A.alias(e["index"], order) != e["index"]),
            "loader_rows_moved": sum(1 for g in A.LOADER_ROWS if A.alias(g, order) != g),
        }
    c4 = {}
    for k in range(1, 8):
        tr = transcript(k, table, lv, stale=True)
        good = transcript(k, table, lv)
        same = ([e["index"] for e in tr["entries"]] == [e["index"] for e in good["entries"]]
                and tr["caches"] == good["caches"])
        o = outcome(lambda: gate(fx, root, tr, L0))
        o["identical_to_valid"] = same
        o["required"] = k != 4
        c4[mode_name(k)] = o
    C["C4_stale_lookback"] = c4

    base = transcript(None, table, lv)
    flips = []
    for i in range(len(base["entries"])):
        tr = transcript(None, table, lv)
        r = bytearray(tr["entries"][i]["row"])
        r[0] ^= 1
        tr["entries"][i]["row"] = bytes(r)
        flips.append(outcome(lambda: gate(fx, root, tr, L0))["refused"])
    for j in range(2):
        le = loader_entries(table, lv)
        r = bytearray(le[j]["row"])
        r[0] ^= 1
        le[j]["row"] = bytes(r)
        flips.append(outcome(lambda: gate(fx, root, base, le))["refused"])
    C["C5_single_bit_flip"] = {"sub_controls": len(flips), "refused": sum(flips)}

    ents = base["entries"]
    a_ref, b_ref = [], []
    for i, e in enumerate(ents):
        j = next(j for j in range(1, len(ents) + 1) if ents[(i + j) % len(ents)]["index"] != e["index"])
        other = ents[(i + j) % len(ents)]
        tr = transcript(None, table, lv)
        tr["entries"][i]["row"] = other["row"]
        a_ref.append(outcome(lambda: gate(fx, root, tr, L0))["refused"])
        tr = transcript(None, table, lv)
        tr["entries"][i]["row"] = other["row"]
        tr["entries"][i]["path"] = other["path"]
        b_ref.append(outcome(lambda: gate(fx, root, tr, L0))["refused"])
    C["C6a_other_rows_bytes_own_opening"] = {"sub_controls": len(a_ref), "refused": sum(a_ref)}
    C["C6b_other_rows_bytes_and_opening"] = {"sub_controls": len(b_ref), "refused": sum(b_ref)}

    bad_root = root[:-1] + bytes([root[-1] ^ 1])
    targets = set(g for e in ents for g in [e["index"]]) | set(A.LOADER_ROWS) | {A.LAST_USED}
    alias_only = sorted(g for g in table if g not in targets)
    t2 = dict(table)
    t2[alias_only[0]] = bytes(256)
    root2 = A.root_levels(t2)
    C["C7a_root_last_bit_flipped"] = outcome(lambda: gate(fx, bad_root, base, loader_entries(table, lv)))
    C["C7b_root_other_tree"] = outcome(lambda: gate(fx, root2, base, loader_entries(table, lv)))
    C["C7b_root_other_tree"]["changed_row"] = alias_only[0]

    c8 = {}
    for g in [A.USED, A.PADDED - 1, A.PADDED, (1 << 28) - 1]:
        c8[str(g)] = outcome(lambda g=g: B.verify_opening(root, fx.used, g, bytes(256), fx.openings[g]))
    for g in [1 << 28, -1]:
        c8[str(g)] = outcome(lambda g=g: B.verify_opening(root, fx.used, g, bytes(256), [b"\0" * 32] * 28))
    # the padding/beyond openings in the fixture are genuine empty-leaf paths: show the hash path itself would
    # reproduce the root if range were not checked (so refusal is by range, not by accident)
    emp = A.EMPTY[0]
    real = {}
    for g in [A.USED, A.PADDED - 1, A.PADDED, (1 << 28) - 1]:
        cur, idx = emp, g
        for sib in fx.openings[g]:
            cur = B.node(sib, cur) if idx & 1 else B.node(cur, sib)
            idx >>= 1
        real[str(g)] = cur == root
    c8["empty_paths_reconstruct_root"] = real
    C["C8_range"] = c8

    # C9 (A3): exact loader-boundary section. Each substitute below is an honestly authenticated row
    # (valid opening against the held root), so only the identity check can refuse it.
    e0, e1 = loader_entries(table, lv)
    other_a = loader_entry(table, lv, A.LAST_USED)          # (127, 1249529), populated, valid opening
    other_b = loader_entry(table, lv, base["entries"][0]["index"])  # first one-shot target, valid opening
    relabel = lambda e, part, r: dict(e, part=part, row_in_part=r)
    c9_cases = {
        "section_missing": None,
        "empty_section": [],
        "omit_boundary_0_1250027": [e1],
        "omit_boundary_1_1250028": [e0],
        "duplicate_1250027": [e0, e0],
        "duplicate_1250028": [e1, e1],
        "reordered": [e1, e0],
        "extra_third_row": [e0, e1, other_a],
        "substitute_slot0_last_used_row": [other_a, e1],
        "substitute_slot1_target_row": [e0, other_b],
        "substitute_slot0_relabelled_as_0_1250027": [relabel(other_a, 0, 1250027), e1],
        "substitute_slot1_relabelled_as_1_0": [e0, relabel(other_b, 1, 0)],
        "slot0_mislabelled_as_1_0": [relabel(e0, 1, 0), e1],
        "slot1_mislabelled_as_0_1250028": [e0, relabel(e1, 0, 1250028)],
        "slot1_index_as_float": [e0, dict(e1, index=1250028.0)],
    }
    c9 = {}
    for nm, ld in c9_cases.items():
        o = outcome(lambda ld=ld: gate(fx, root, base, ld))
        o["pre_a3_gate_refused"] = outcome(lambda ld=ld: legacy_gate(fx, root, base, ld))["refused"]
        c9[nm] = o
    C["C9_loader_identity"] = c9
    c9_honest = outcome(lambda: gate(fx, root, base, L0))

    # verdict
    def all_true(d):
        return all(d.values())
    ag_ok = all(v["row_ids_equal"] and v["rows_equal"] and v["caches_equal"] and v["equals_one_shot"]
                for v in agree.values())
    const_ok = all(rec["checks"]["constants"][x] for x in ["b_matches_fixture", "a_matches_frozen", "a_equals_b"])
    lc_ok = all(v["resolved"] == v["expected"] and v["bytes_match_a"] and v["accepted"] for v in lc.values())
    root_ok = rec["checks"]["root"]["a_levels_equals_held"] and rec["checks"]["root"]["a_recursive_equals_held"]
    valid_ok = all_true(valid) and fx_open_ok
    size_ok = len(committed) < (1 << 20) and len(table) < (1 << 20) and rec["fixture_identical_to_committed"]
    ctrl = {
        "C1": all(v["refused"] for v in C["C1_wrong_eos_248046"].values()),
        "C2": all(v["refused"] for v in C["C2_trigram_before_bigram"].values()),
        "C3": all(C[n]["one-shot+loader"]["refused"] for n in ["C3a_parts_0_1_swapped",
                                                              "C3b_lexicographic_shard_order"]),
        "C4": all(v["refused"] for v in c4.values() if v["required"]) and (
            not c4["split_at=4"]["refused"]) and c4["split_at=4"]["identical_to_valid"],
        "C5": C["C5_single_bit_flip"]["refused"] == C["C5_single_bit_flip"]["sub_controls"] == 130,
        "C6": (C["C6a_other_rows_bytes_own_opening"]["refused"] == 128
               and C["C6b_other_rows_bytes_and_opening"]["refused"] == 128),
        "C7": C["C7a_root_last_bit_flipped"]["refused"] and C["C7b_root_other_tree"]["refused"],
        "C8": all(c8[str(g)]["refused"] for g in [A.USED, A.PADDED - 1, A.PADDED, (1 << 28) - 1, 1 << 28, -1]),
        "C9": all(v["refused"] for v in c9.values()) and len(c9) == 15 and not c9_honest["refused"],
    }
    summary = {"constants": const_ok, "agreement": ag_ok, "loader_controls": lc_ok, "root": root_ok,
               "valid_accepted": valid_ok, "size_and_sparsity": size_ok and rec["payloads_distinct"], **ctrl}
    rec["summary"] = summary
    rec["verdict"] = "PASS" if all(summary.values()) else "STOP"
    rec["record_sha256"] = hashlib.sha256(json.dumps(rec, sort_keys=True, default=str).encode()).hexdigest()
    rec["utc_start"] = start
    rec["elapsed_s"] = round(time.time() - t0, 3)
    # ru_maxrss carries the pre-exec high-water mark of the forking parent on Linux, so use VmHWM
    rec["ru_maxrss_kib_inherited"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rec["max_rss_kib"] = vm_hwm_kib()
    rec["rss_under_512mib"] = rec["max_rss_kib"] < 512 * 1024
    rec["verdict"] = rec["verdict"] if rec["rss_under_512mib"] else "STOP"
    with open(os.path.join(HERE, "runs", "a3-run-%d.json" % run_id), "w") as f:
        json.dump(rec, f, indent=1, sort_keys=True)
        f.write("\n")
    print(run_id, rec["verdict"], rec["record_sha256"], rec["elapsed_s"], rec["max_rss_kib"],
          [k for k, v in summary.items() if not v])


if __name__ == "__main__":
    main(int(sys.argv[1]))
