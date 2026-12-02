#!/usr/bin/env python3
"""Registered run of 20261202-253-inkling-contract (PREREG.md, Amendments).

Usage: run.py <variant> <hub dir> <out json>
  variant 0 = registered fixtures, variant 1 = debug fixtures (never used for a verdict).
  hub dir holds <stock|edit>/<file> for the 7 pinned files of each revision (outside the repository).

For every fixture: the ORACLE (research/operators/inkling_contract/oracle.py, stdlib only) fixes the expected values
first, then the CANDIDATE (candidate.py: PR #230's inkcore/run unchanged + numpy readers) runs, then they are compared.
Controls run the candidate with the registered fault and must produce at least one mismatch in the named check."""
import hashlib
import json
import math
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.normpath(os.path.join(HERE, "..", "..", "research", "operators", "inkling_contract")))
import contract as C  # noqa: E402
import fixtures as FX  # noqa: E402
import oracle as O  # noqa: E402

TOL = 1e-12


def flat(x):
    if isinstance(x, (list, tuple)):
        out = []
        for v in x:
            out.extend(flat(v))
        return out
    return [x]


def cmp(oracle_v, cand_v, kind):
    """kind 'exact' or 'float'. Returns dict(n, mismatches, max_rel, first)."""
    a, b = flat(oracle_v), flat(cand_v)
    if len(a) != len(b):
        return dict(n=len(a), n_cand=len(b), mismatches=max(len(a), len(b)), max_rel=None,
                    first=dict(index=None, oracle="len %d" % len(a), candidate="len %d" % len(b)))
    mism, mx, first = 0, 0.0, None
    for i, (p, q) in enumerate(zip(a, b)):
        if kind == "exact":
            bad = not (p == q)
        else:
            rel = abs(float(p) - float(q)) / max(1.0, abs(float(p)))
            if not math.isfinite(rel):
                rel = float("inf")
            bad = rel > TOL
            mx = max(mx, rel)
        if bad:
            mism += 1
            if first is None:
                first = dict(index=i, oracle=p, candidate=q)
    return dict(n=len(a), mismatches=mism, max_rel=(mx if kind == "float" else None), first=first)


def site(rec, name, oracle_v, cand_v, kind):
    r = cmp(oracle_v, cand_v, kind)
    r["kind"] = kind
    rec[name] = r
    return r


def control(rec, name, check):
    rec[name] = dict(detected=bool(check["mismatches"] > 0), mismatches=check["mismatches"], n=check["n"])


# ---------------------------------------------------------------- fixtures
def run_f1(variant, cand, out, ctl):
    # attempt until every row has |g - u| > 0.25 (PREREG F1), fixed by the oracle before the candidate runs
    for attempt in range(50):
        fx = FX.f1(variant, attempt)
        exp_f, (G, U, D) = O.f1_float(fx)
        if all(abs(a - b) > 0.25 for a, b in zip(exp_f["g"], exp_f["u"])) and \
                all(gc != uc for gc, uc in zip(fx["gate_codes"], fx["up_codes"])):
            break
    else:
        raise SystemExit("F1: no fixture attempt met the |g-u| > 0.25 condition")
    exp_i = O.f1_int(fx, G, U, D)
    packed, scales = O.pack_w13(fx["gate_codes"], fx["gate_scales"], fx["up_codes"], fx["up_scales"])
    p2 = O.pack_rows(fx["down_codes"])
    A, B = cand.f1(fx, packed, scales, p2, fx["down_scales"])
    rec = dict(attempt=fx["attempt"], d=fx["d"], ff=fx["ff"], min_abs_g_minus_u=min(abs(a - b) for a, b in zip(exp_f["g"], exp_f["u"])))
    for k in ("g", "u", "h", "y"):
        site(rec, "A." + k, exp_f[k], A[k], "float")
    for k in ("Em", "eg", "eu", "ed", "m", "gw", "uw", "keyA", "keyB", "prod", "y", "w_outside_13bit"):
        site(rec, "B." + k, exp_i[k], B[k], "exact")
    out["F1"] = rec
    As, Bs = cand.f1(fx, packed, scales, p2, fx["down_scales"], swap=True)
    control(ctl, "C1.armA.g", cmp(exp_f["g"], As["g"], "float"))
    control(ctl, "C1.armB.gw", cmp(exp_i["gw"], Bs["gw"], "exact"))
    return exp_f, exp_i


def run_f2(variant, cand, out, ctl):
    fx = FX.f2(variant)
    ei, ef = O.f2_int(fx), O.f2_float(fx)
    rec = dict(tie=fx["tie"])
    c_sorted = sorted(ei["corrected"], reverse=True)
    rec["int_tie_exact"] = c_sorted[C.TOP_K - 1] == c_sorted[C.TOP_K] and ei["corrected"][fx["tie"][0]] == ei["corrected"][fx["tie"][1]] \
        and ei["s"][fx["tie"][0]] != ei["s"][fx["tie"][1]]
    f_sorted = sorted(ef["corrected"], reverse=True)
    rec["float_tie_exact"] = f_sorted[C.TOP_K - 1] == f_sorted[C.TOP_K] and ef["corrected"][fx["tie"][0]] == ef["corrected"][fx["tie"][1]] \
        and ef["s"][fx["tie"][0]] != ef["s"][fx["tie"][1]]
    rec["expected_int_sel"], rec["expected_int_w"] = ei["sel"], ei["w"]
    rec["expected_float_sel"] = ef["sel"]
    ci, cf = cand.f2_int(fx), cand.f2_float(fx)
    for k in ("lr", "s", "corrected", "sel", "w"):
        site(rec, "int." + k, ei[k], ci[k], "exact")
    site(rec, "float.sel", ef["sel"], cf["sel"], "exact")
    for k in ("logit", "s", "corrected", "w"):
        site(rec, "float." + k, ef[k], cf[k], "float")
    out["F2"] = rec
    hi_i, hi_f = cand.f2_int(fx, tie="highest"), cand.f2_float(fx, tie="highest")
    control(ctl, "C2.int.sel", cmp(ei["sel"], hi_i["sel"], "exact"))
    control(ctl, "C2.int.w", cmp(ei["w"], hi_i["w"], "exact"))
    control(ctl, "C2.float.sel", cmp(ef["sel"], hi_f["sel"], "exact"))
    control(ctl, "C2.float.w", cmp(ef["w"], hi_f["w"], "float"))
    # the oracle's own highest-index rule must also differ (the tie is real, not an artefact of one reader)
    rec["oracle_highest_differs"] = O.f2_int(fx, "highest")["sel"] != ei["sel"] and O.f2_float(fx, "highest")["sel"] != ef["sel"]


def run_f3(variant, cand, out):
    fx = FX.f3(variant)
    e = O.f3(fx)
    c = cand.f3(fx)
    rec = dict(e_expected=e["e"], scaled=e["scaled"], w_rne=e["w_rne"], w_rha=e["w_rha"], rq=e["rq"],
               fold_cases_needing_rounding=e["fold_rounded"])
    for k in ("e", "w_rne", "w_rha", "rq"):
        site(rec, k, e[k], c[k], "exact")
    site(rec, "fold", e["fold"], c["fold"], "exact")
    rec["rne_vs_rha_differ"] = sum(1 for a, b in zip(e["w_rne"], e["w_rha"]) if a != b)
    ties_up = [O.rq(a, 1) for a in fx["acc"]]
    rne_half = [O.rne_frac(O.Fraction(a, 2)) for a in fx["acc"]]
    rec["rq_vs_rne_differ"] = sum(1 for a, b in zip(ties_up, rne_half) if a != b)
    out["F3"] = rec


def run_f4(variant, cand, out, ctl):
    fx = FX.f4(variant)
    e = O.f4(fx)
    c = cand.f4(fx)
    rec = dict(T=fx["T"], C=fx["C"], split=fx["split"])
    for key in sorted(e):
        r = {}
        for k in ("output", "history_after_prefill", "history_after_whole", "history_after_split", "req2_start_history"):
            site(r, k, e[key][k], c[key][k], "float")
        site(r, "split_vs_whole(candidate)", c[key]["output"], c[key]["split_output"], "float")
        site(r, "steps_vs_whole(candidate)", c[key]["output"], c[key]["step_output"], "float")
        site(r, "split_vs_whole(oracle)", e[key]["output"], e[key]["split_output"], "float")
        site(r, "fresh_history_zero", [0.0] * len(flat(c[key]["req2_start_history"])), c[key]["req2_start_history"], "float")
        site(r, "fresh_vs_whole_from_zero", e[key]["req2_whole_from_zero"], c[key]["req2_output"], "float")
        rec[key] = r
    out["F4"] = rec
    cs = cand.f4(fx, stale=True)
    for key in sorted(e):
        control(ctl, "C3.conv.%s.fresh_history_zero" % key,
                cmp([0.0] * len(flat(cs[key]["req2_start_history"])), cs[key]["req2_start_history"], "float"))
        control(ctl, "C3.conv.%s.fresh_vs_whole_from_zero" % key,
                cmp(e[key]["req2_whole_from_zero"], cs[key]["req2_output"], "float"))


SCHED_FIELDS = ("layer", "pass_", "slot", "input", "completed_blocks", "message", "partial_block_reset", "blocks_after")


def sched_tags(s):
    return [[json.dumps(v[f], sort_keys=True) for f in SCHED_FIELDS] for v in s]


def run_f5(variant, cand, out, ctl):
    fx = FX.f5(variant)
    e = O.f5(fx)
    c = cand.f5(fx)
    rec = dict(n_visits=len(e["schedule"]), n_slots_expected=e["n_slots"], expected_n_slots_formula=C.N_SLOTS)
    site(rec, "schedule", sched_tags(e["schedule"]), sched_tags(c["schedule"]), "exact")
    site(rec, "n_slots", e["n_slots"], c["n_slots"], "exact")
    site(rec, "slots_after_prefill", e["slots_after_prefill"], c["slots_after_prefill"], "exact")
    site(rec, "whole", e["whole"], c["whole"], "float")
    site(rec, "split_vs_whole(candidate)", c["whole"], c["split"], "float")
    site(rec, "fresh_slots_before", [], c["fresh_slots_before"], "exact")
    site(rec, "fresh_req2", e["req2"], c["req2"], "float")
    rec["schedule_expected"] = [dict((f, v[f]) for f in ("layer", "pass_", "slot", "input", "completed_blocks", "message")) for v in e["schedule"]]
    out["F5"] = rec
    cf = cand.f5(fx, carry_final=True)
    control(ctl, "C4.carry_final.schedule", cmp(sched_tags(e["schedule"]), sched_tags(cf["schedule"]), "exact"))
    control(ctl, "C4.carry_final.whole", cmp(e["whole"], cf["whole"], "float"))
    cr = cand.f5(fx, reuse_slot=True)
    control(ctl, "C5.reuse_slot.schedule", cmp(sched_tags(e["schedule"]), sched_tags(cr["schedule"]), "exact"))
    control(ctl, "C5.reuse_slot.n_slots", cmp(e["n_slots"], cr["n_slots"], "exact"))
    cst = cand.f5(fx, stale=True)
    control(ctl, "C3.loop.fresh_slots_before", cmp([], cst["fresh_slots_before"], "exact"))
    control(ctl, "C3.loop.fresh_req2", cmp(e["req2"], cst["req2"], "float"))


def run_f6(variant, cand, out, ctl):
    fx = FX.f6(variant)
    rec = dict(lo_id=fx["lo_id"], hi_id=fx["hi_id"], pad_id=fx["pad_id"], gen_id=fx["gen_id"])
    ea, eb = O.head_choice(fx["a"]), O.head_choice(fx["b"])
    rec["F6a_expected"], rec["F6b_expected"] = ea[0], eb[0]
    rec["F6a_capped_tie_exact"] = (C.LOGIT_CAP * math.tanh(fx["a"][fx["lo_id"]] / C.LOGIT_CAP)
                                  == C.LOGIT_CAP * math.tanh(fx["a"][fx["hi_id"]] / C.LOGIT_CAP))
    site(rec, "F6a.id", ea[0], cand.head_choice(fx["a"])[0], "exact")
    site(rec, "F6b.id", eb[0], cand.head_choice(fx["b"])[0], "exact")
    s1 = O.stop_step(fx["emitted"], fx["prompt_len"])
    s2 = O.stop_step([t for t in fx["emitted"] if t != C.EOS], C.MAX_POSITIONS - 4)
    rec["stop_expected"] = [s1, s2]
    site(rec, "stop.eos", [s1["n_emitted"], s1["reason"]], [cand.stop_step(fx["emitted"], fx["prompt_len"])[k] for k in ("n_emitted", "reason")], "exact")
    c2 = cand.stop_step([t for t in fx["emitted"] if t != C.EOS], C.MAX_POSITIONS - 4)
    site(rec, "stop.length", [s2["n_emitted"], s2["reason"]], [c2["n_emitted"], c2["reason"]], "exact")
    out["F6"] = rec
    control(ctl, "C6.no_unpad.F6b", cmp(eb[0], cand.head_choice(fx["b"], unpad=False)[0], "exact"))
    control(ctl, "C6.no_cap.F6a", cmp(ea[0], cand.head_choice(fx["a"], cap=False)[0], "exact"))


def run_f0(hub_dir, out):
    import text as TX
    rec = {}
    hashes = {}
    ids = {}
    for rev in ("stock", "edit"):
        hashes[rev] = {}
        for fn in C.PINNED_FILES:
            p = os.path.join(hub_dir, rev, fn)
            hashes[rev][fn] = hashlib.sha256(open(p, "rb").read()).hexdigest()
        r = TX.f0(os.path.join(hub_dir, rev, "tokenizer.json"))
        rr = dict(rendered_sha256=r["rendered_sha256"], rendered_bytes=r["rendered_bytes"], n_ids=r["n_ids"],
                  ids=r["candidate_ids"])
        site(rr, "ids_oracle_vs_candidate", r["oracle_ids"], r["candidate_ids"], "exact")
        site(rr, "decode_equals_bytes", True, r["decode_equals_bytes"], "exact")
        site(rr, "no_bos", False, r["bos_present"], "exact")
        site(rr, "fits_positions", True, r["fits_positions"], "exact")
        rec[rev] = rr
        ids[rev] = r["candidate_ids"]
    site(rec, "stock_vs_edit_ids", ids["stock"], ids["edit"], "exact")
    rec["pinned_file_sha256"] = hashes
    out["F0"] = rec


def collect_sites(d, prefix=""):
    res = []
    for k, v in d.items():
        if isinstance(v, dict) and "mismatches" in v and "kind" in v:
            res.append((prefix + k, v))
        elif isinstance(v, dict):
            res.extend(collect_sites(v, prefix + k + "/"))
    return res


def main():
    variant = int(sys.argv[1])
    hub_dir = sys.argv[2]
    out_path = sys.argv[3]
    t0 = time.time()
    start = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    import candidate as cand
    fixtures, controls = {}, {}
    run_f0(hub_dir, fixtures)
    run_f1(variant, cand, fixtures, controls)
    run_f2(variant, cand, fixtures, controls)
    run_f3(variant, cand, fixtures)
    run_f4(variant, cand, fixtures, controls)
    run_f5(variant, cand, fixtures, controls)
    run_f6(variant, cand, fixtures, controls)
    sites = collect_sites(fixtures)
    failing = [(n, s) for n, s in sites if s["mismatches"] > 0]
    undetected = [n for n, c in controls.items() if not c["detected"]]
    preconds = dict(F2_int_tie_exact=fixtures["F2"]["int_tie_exact"], F2_float_tie_exact=fixtures["F2"]["float_tie_exact"],
                    F2_oracle_highest_differs=fixtures["F2"]["oracle_highest_differs"],
                    F6a_capped_tie_exact=fixtures["F6"]["F6a_capped_tie_exact"],
                    F3_rne_vs_rha_differ=fixtures["F3"]["rne_vs_rha_differ"] > 0,
                    F3_rq_vs_rne_differ=fixtures["F3"]["rq_vs_rne_differ"] > 0)
    summary = dict(n_sites=len(sites), n_failing_sites=len(failing),
                   first_failing=(dict(site=failing[0][0], **failing[0][1]) if failing else None),
                   n_controls=len(controls), undetected_controls=undetected, preconditions=preconds,
                   verdict=("PASS" if not failing and not undetected and all(preconds.values()) else "FAIL"))
    fx_blob = json.dumps(dict(fixtures=fixtures, controls=controls), sort_keys=True, default=str)
    res = dict(experiment="20261202-253-inkling-contract", contract=C.NAME, variant=variant, utc_start=start,
               fixtures_sha256=hashlib.sha256(fx_blob.encode()).hexdigest(), summary=summary,
               fixtures=fixtures, controls=controls, seconds=round(time.time() - t0, 2))
    if os.path.exists(out_path):
        raise SystemExit("refusing to overwrite " + out_path)
    with open(out_path, "w") as f:
        json.dump(res, f, indent=1, sort_keys=True, default=str)
    print(json.dumps(dict(variant=variant, verdict=summary["verdict"], n_sites=len(sites), n_failing=len(failing),
                          undetected=undetected, preconditions=preconds, fixtures_sha256=res["fixtures_sha256"],
                          first_failing=summary["first_failing"]), default=str))


if __name__ == "__main__":
    main()
