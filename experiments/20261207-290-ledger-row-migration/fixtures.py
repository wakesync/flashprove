#!/usr/bin/env python3
"""Registered fixtures F+1, F-1 .. F-7 of PREREG.md (F+2, F+3 and F-8 are the real-tree checks and
research/coverage/selftest_checker.py). Each case runs in a temporary copy of research/results.d/
and the three aggregates; the repository is never written.

  python3 experiments/20261207-290-ledger-row-migration/fixtures.py [--json OUT]

Exit 0 only if every positive case passes and every negative case is refused with exit 1 (exit 3 =
render lag only, distinct from a validation failure, is expected only where registered).
"""
import contextlib
import importlib.util
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True, check=True).stdout.strip()
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import ledger  # noqa: E402

D = os.path.join(ROOT, ledger.DIR_REL)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, os.path.join(ROOT, path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


UR = load("update_results", "scripts/update-results.py")
CC = load("check_claims", "scripts/check-claims.py")
LD = load("check_ledger_diff", "scripts/check-ledger-diff.py")

# Valid new rows: evidence and metric source/commit are real files at a real ancestor commit.
EV = "experiments/20261202-280-inkling-agreeing-expert-error/RESULTS.md"
SRCF = "experiments/20261202-280-inkling-agreeing-expert-error/runs/summary.json"
COMMIT = "41d6c9f4628243d12bc6c37bc59057c467f68ea6"


def row(rid, pr, title):
    return (f"id: {rid}\n"
            f"title: \"{title}\"\n"
            f"status: measured\n"
            f"replication: unreplicated\n"
            f"pr: {pr}\n"
            f"summary: \"fixture row {rid}, not a result\"\n"
            f"conditions: \"fixture\"\n"
            f"evidence: [{EV}]\n"
            f"metrics:\n"
            f"  - {{\"name\": \"fixture_{pr}\", \"stat\": \"single\", \"value\": 1, \"unit\": \"count\", \"n\": 1, "
            f"\"spread\": null, \"hardware\": \"cpu-epyc-rome-kvm-16\", \"date\": \"2026-12-02\", "
            f"\"commit\": \"{COMMIT}\", \"source\": \"{SRCF}\"}}\n").encode()


ALPHA = ("p00901-fixture-alpha.yaml", row("fixture-alpha", 901, "Fixture alpha"))
BETA = ("p00902-fixture-beta.yaml", row("fixture-beta", 902, "Fixture beta"))


class Tree:
    def __init__(self, t, tag):
        self.dir = os.path.join(t, tag, "results.d")
        shutil.copytree(D, self.dir)
        self.y = os.path.join(t, tag, "results.yaml")
        self.r = os.path.join(t, tag, "README.md")
        self.c = os.path.join(t, tag, "CLAIMS.md")
        for src, dst in (("research/results.yaml", self.y), ("README.md", self.r), ("CLAIMS.md", self.c)):
            shutil.copyfile(os.path.join(ROOT, src), dst)

    def args(self):
        return ["--dir", self.dir, "--yaml", self.y, "--readme", self.r, "--claims", self.c]

    def put(self, name, data):
        with open(os.path.join(self.dir, name), "wb") as h:
            h.write(data)

    def path(self, name):
        return os.path.join(self.dir, name)

    def outputs(self):
        return tuple(open(p, "rb").read() for p in (self.y, self.r, self.c))


def run(fn, argv):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
        rc = fn(argv)
    return rc, buf.getvalue().strip()


def gen(tr, check=False):
    return run(UR.main, tr.args() + (["--check"] if check else []))


def claims(tr):
    return run(CC.main, tr.args())


def diff(tr):
    return run(LD.main, ["--base-dir", D, "--dir", tr.dir])


def edit_metric(data, old, new):
    assert data.count(old) >= 1, old
    return data.replace(old, new, 1)


def main():
    if "--write-fixtures" in sys.argv:  # the two positive PR fragments, for merge_sim.sh
        out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fixtures")
        os.makedirs(out, exist_ok=True)
        for n, b in (ALPHA, BETA):
            with open(os.path.join(out, n), "wb") as h:
                h.write(b)
        return 0
    res = {}

    def record(name, expect, got, out):
        ok = got == expect
        res[name] = {"expected": expect, "got": got, "ok": ok, "output": out[-600:]}
        print(f"{'ok  ' if ok else 'FAIL'} {name}: expected {expect}, got {got}")

    with tempfile.TemporaryDirectory() as t:
        # F+1: two PR fragments in either order.
        orders = {}
        for tag, seq in (("ab", (ALPHA, BETA)), ("ba", (BETA, ALPHA))):
            tr = Tree(t, tag)
            for n, b in seq:
                tr.put(n, b)
                gen(tr)  # each PR's own render on top of the other
            rc, out = gen(tr)
            rc2, out2 = gen(tr, check=True)
            rc3, out3 = claims(tr)
            rc4, out4 = diff(tr)
            orders[tag] = tr.outputs()
            y = orders[tag][0]
            both = b"  - id: fixture-alpha\n" in y and b"  - id: fixture-beta\n" in y \
                and b"`fixture-alpha`" in orders[tag][2] and b"`fixture-beta`" in orders[tag][2] \
                and b"| Fixture alpha |" in orders[tag][1] and b"| Fixture beta |" in orders[tag][1]
            record(f"F+1_{tag}_render_check_claims_diff", (0, 0, 0, 0, True), (rc, rc2, rc3, rc4, both), "\n".join((out, out2, out3, out4)))
        record("F+1_order_independent_bytes", True, orders["ab"] == orders["ba"], "")
        y = orders["ab"][0]
        tail = y[-len(ledger.indent(BETA[1])) - 40:]
        record("F+1_separator_before_p_rows", True,
               b"\n\n  - id: fixture-alpha\n" in y and b"\n\n  - id: fixture-beta\n" in y, tail.decode(errors="replace"))

        # F-1: duplicate id in otherwise valid files.
        tr = Tree(t, "dup")
        tr.put("p00901-dup.yaml", row("dup", 901, "Dup one"))
        tr.put("p00903-dup.yaml", row("dup", 903, "Dup two"))
        record("F-1_duplicate_id_generator", 1, gen(tr, True)[0], gen(tr, True)[1])
        record("F-1_duplicate_id_ledger_diff", 1, *diff(tr))

        # F-2: deletion of a prior row.
        tr = Tree(t, "del")
        os.remove(tr.path("a050-cpu-phase-cost-7.yaml"))
        record("F-2_deletion_ledger_diff", 1, *diff(tr))
        rc, out = claims(tr)
        record("F-2_deletion_check_claims", 1, rc, out)

        # F-3: rename of a prior row's file.
        tr = Tree(t, "ren")
        os.rename(tr.path("a050-cpu-phase-cost-7.yaml"), tr.path("p00106-cpu-phase-cost-7.yaml"))
        record("F-3_rename_ledger_diff", 1, *diff(tr))

        # F-4: changed evidence pointers on a prior row.
        name = "a093-inkling-agreeing-expert-error.yaml"
        base = open(os.path.join(D, name), "rb").read()
        cases = {
            "commit": edit_metric(base, b'"commit": "41d6c9f4628243d12bc6c37bc59057c467f68ea6"',
                                  b'"commit": "91ea6241fc7275968a2de1f954615e04ec940e94"'),
            "source": edit_metric(base, b'"source": "experiments/20261202-280-inkling-agreeing-expert-error/runs/summary.json"',
                                  b'"source": "experiments/20261202-280-inkling-agreeing-expert-error/RESULTS.md"'),
            "name": edit_metric(base, b'"name": "att280_h08_error_max"', b'"name": "att280_h08_error_max_v2"'),
            "metric_removed": b"\n".join(ln for ln in base.split(b"\n") if b'"att280_h08_error_max"' not in ln),
            "evidence": base.replace(b"evidence: [", b"evidence: [experiments/20261202-280-inkling-agreeing-expert-error/README.md, ", 1),
        }
        for k, data in cases.items():
            tr = Tree(t, "ev-" + k)
            tr.put(name, data)
            record(f"F-4_changed_{k}_ledger_diff", 1, *diff(tr))

        # F-5: stale render with an invalid source vs pure render lag.
        tr = Tree(t, "stale-invalid")
        tr.put("p00904-fixture-bad.yaml", row("fixture-bad", 904, "Fixture bad").replace(b'"unit": "count"', b'"unit": "furlongs"'))
        record("F-5_stale_render_invalid_source", 1, *gen(tr, True))
        tr = Tree(t, "stale-valid")
        tr.put(*ALPHA)
        record("F-5_render_lag_only", 3, *gen(tr, True))
        tr = Tree(t, "stale-invalid-evidence")
        tr.put("p00905-fixture-noev.yaml", row("fixture-noev", 905, "Fixture noev").replace(EV.encode(), b"experiments/no/such/RESULTS.md"))
        record("F-5_stale_render_missing_evidence", 1, *gen(tr, True))

        # F-6: layout errors.
        bad = {
            "pr_mismatch": ("p00907-fixture-pr.yaml", row("fixture-pr", 908, "Fixture pr")),
            "id_mismatch": ("p00909-fixture-x.yaml", row("fixture-y", 909, "Fixture id")),
            "null_pr": ("p00910-fixture-null.yaml", row("fixture-null", 910, "Fixture null").replace(b"pr: 910", b"pr: null")),
            "new_legacy_row": ("a094-fixture-legacy.yaml", row("fixture-legacy", 911, "Fixture legacy").replace(b"pr: 911", b"pr: null")),
            "unknown_file": ("notes.txt", b"hello\n"),
            "p_row_extra_blank": ("p00912-fixture-blank.yaml", row("fixture-blank", 912, "Fixture blank") + b"\n"),
        }
        for k, (n, b) in bad.items():
            tr = Tree(t, "lay-" + k)
            tr.put(n, b)
            rc_g, out_g = gen(tr, True)
            rc_d, out_d = diff(tr)
            record(f"F-6_{k}", (1, 1), (rc_g, rc_d), out_g + "\n" + out_d)

        # F-7: parity, lost separator and normalized exception must fail bootstrap parity with an offset.
        for k, (fname, mut) in {
            "lost_separator_after_001": ("a001-cpu-reader-dense-table-parity.yaml", lambda b: b[:-1]),
            "normalized_client_envelope_9": ("a056-client-envelope-9.yaml", lambda b: b + b"\n"),
            "normalized_qwen_served_refusal_target": ("a065-qwen-served-refusal-target.yaml", lambda b: b + b"\n"),
        }.items():
            tr = Tree(t, "par-" + k)
            tr.put(fname, mut(open(os.path.join(D, fname), "rb").read()))
            rc, out = run(LD.main, ["--base", ledger.MIGRATION_BASE, "--dir", tr.dir])
            record(f"F-7_{k}", (1, True), (rc, "at byte" in out), out)

    ok = all(v["ok"] for v in res.values())
    print(f"fixtures: {'PASS' if ok else 'FAIL'} ({sum(v['ok'] for v in res.values())} of {len(res)} as registered)")
    if "--json" in sys.argv:
        p = sys.argv[sys.argv.index("--json") + 1]
        with open(p, "w", encoding="utf-8") as h:
            json.dump({"ok": ok, "cases": res}, h, indent=1, sort_keys=True)
            h.write("\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
