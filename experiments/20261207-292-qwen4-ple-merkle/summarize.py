"""Summarise registered runs (#292).

  python3 -B summarize.py      A3 runs: runs/a3-run-1..5.json -> runs/a3-summary.json
  python3 -B summarize.py pre  pre-A3 runs: runs/run-1..5.json -> runs/summary.json (kept as committed)
"""
import hashlib
import json
import os
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
VOLATILE = {"run", "utc_start", "elapsed_s", "max_rss_kib", "ru_maxrss_kib_inherited", "rss_under_512mib",
            "record_sha256"}


def content_hash(rec):
    body = {k: v for k, v in rec.items() if k not in VOLATILE}
    return hashlib.sha256(json.dumps(body, sort_keys=True, default=str).encode()).hexdigest()


def main(pre=False):
    stem, out_name = ("run", "summary.json") if pre else ("a3-run", "a3-summary.json")
    runs = []
    for i in range(1, 6):
        with open(os.path.join(HERE, "runs", stem + "-%d.json" % i)) as f:
            runs.append(json.load(f))
    hashes = [content_hash(r) for r in runs]
    el = [r["elapsed_s"] for r in runs]
    rss = [r["max_rss_kib"] for r in runs]
    r1 = runs[0]
    C = r1["controls"]
    out = {
        "verdicts": [r["verdict"] for r in runs],
        "verdict": "PASS" if all(r["verdict"] == "PASS" for r in runs) and len(set(hashes)) == 1 else "STOP",
        "content_hashes_excluding_run_id_and_timing": hashes,
        "content_hashes_identical": len(set(hashes)) == 1,
        "record_sha256_as_written": [r["record_sha256"] for r in runs],
        "record_sha256_note": "record_sha256 written by run.py includes the run number, so it differs by construction; "
                              "content_hashes exclude run number, timestamps, elapsed time and RSS.",
        "summary_flags_run1": r1["summary"],
        "fixture_bytes": r1["fixture_bytes"],
        "fixture_sha256": r1["fixture_sha256"],
        "populated_rows": r1["populated_rows"],
        "root_hex": r1["checks"]["root"]["root_hex"],
        "row_ids_compared_per_mode": 128,
        "modes": list(r1["checks"]["agreement"].keys()),
        "one_shot_row_ids_sha256": r1["checks"]["agreement"]["one-shot"]["row_ids_sha256"],
        "one_shot_rows_sha256": r1["checks"]["agreement"]["one-shot"]["rows_sha256"],
        "final_cache_one_shot": r1["checks"]["agreement"]["one-shot"]["caches"],
        "loader_controls": r1["checks"]["loader_controls"],
        "controls": {
            "C1_refused_modes": sum(v["refused"] for v in C["C1_wrong_eos_248046"].values()),
            "C2_refused_modes": sum(v["refused"] for v in C["C2_trigram_before_bigram"].values()),
            "C3a_refused": C["C3a_parts_0_1_swapped"]["one-shot+loader"]["refused"],
            "C3b_refused": C["C3b_lexicographic_shard_order"]["one-shot+loader"]["refused"],
            "C3_info": ({n: {k: v for k, v in C[n].items()} for n in
                         ["C3a_parts_0_1_swapped", "C3b_lexicographic_shard_order"]} if pre
                        else r1["diagnostics"]),
            "C4_required_refused": sum(v["refused"] for v in C["C4_stale_lookback"].values() if v["required"]),
            "C4_split4": C["C4_stale_lookback"]["split_at=4"],
            "C5": C["C5_single_bit_flip"],
            "C6a": C["C6a_other_rows_bytes_own_opening"],
            "C6b": C["C6b_other_rows_bytes_and_opening"],
            "C7a_refused": C["C7a_root_last_bit_flipped"]["refused"],
            "C7b_refused": C["C7b_root_other_tree"]["refused"],
            "C8": C["C8_range"],
            **({} if pre else {
                "C9_loader_identity_refused": sum(v["refused"] for v in C["C9_loader_identity"].values()),
                "C9_loader_identity_cases": len(C["C9_loader_identity"]),
                "C9_pre_a3_gate_refused": sum(v["pre_a3_gate_refused"] for v in C["C9_loader_identity"].values()),
                "C9": C["C9_loader_identity"]}),
        },
        "elapsed_s": {"median": statistics.median(el), "sd": statistics.stdev(el), "min": min(el), "max": max(el)},
        "max_rss_kib": {"median": statistics.median(rss), "min": min(rss), "max": max(rss)},
    }
    with open(os.path.join(HERE, "runs", out_name), "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)
        f.write("\n")
    print(out["verdict"], out["content_hashes_identical"], hashes[0], out["elapsed_s"], out["max_rss_kib"])


if __name__ == "__main__":
    main(pre=sys.argv[1:] == ["pre"])
