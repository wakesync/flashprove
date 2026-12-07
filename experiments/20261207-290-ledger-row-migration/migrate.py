#!/usr/bin/env python3
"""One-off migration (issue #290): split research/results.yaml at the migration base into
research/results.d/ and prove P-A and P-B of PREREG.md against the Git blob.

  python3 experiments/20261207-290-ledger-row-migration/migrate.py write   create results.d/ (refuses if it exists)
  python3 experiments/20261207-290-ledger-row-migration/migrate.py prove   P-A, P-B only (reads results.d/)

Reads the base blob with `git show`, never the working-tree results.yaml.
"""
import hashlib
import os
import subprocess
import sys

import yaml

ROOT = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True, check=True).stdout.strip()
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import ledger  # noqa: E402

D = os.path.join(ROOT, ledger.DIR_REL)


def blob(path, rev=ledger.MIGRATION_BASE):
    return subprocess.run(["git", "-C", ROOT, "show", f"{rev}:{path}"], capture_output=True, check=True).stdout


def sha(b):
    return hashlib.sha256(b).hexdigest()


def first_diff(a, b):
    n = min(len(a), len(b))
    for i in range(n):
        if a[i] != b[i]:
            return i
    return n if len(a) != len(b) else None


def write():
    if os.path.exists(D):
        print(f"refusing: {ledger.DIR_REL} exists")
        return 2
    base = blob("research/results.yaml")
    head, rows = ledger.split_aggregate(base)
    os.makedirs(D)
    with open(os.path.join(D, ledger.HEAD), "wb") as h:
        h.write(head)
    for i, (rid, slc) in enumerate(rows, 1):
        with open(os.path.join(D, ledger.legacy_name(i, rid)), "wb") as h:
            h.write(ledger.dedent(slc))
    print(f"wrote {ledger.DIR_REL}/{ledger.HEAD} and {len(rows)} legacy fragments")
    return 0


def prove():
    ok = True
    base = blob("research/results.yaml")
    head, frags = ledger.read_fragments(D)
    errs, parsed = ledger.layout_errors(frags)
    for e in errs:
        print("LAYOUT FAIL", e)
        ok = False
    # P-A: re-indent and concatenate the legacy slices with the original header.
    legacy = [(n, b) for n, b in frags if ledger.LEGACY_RE.match(n)]
    cat = head + b"".join(ledger.indent(b) for _, b in legacy)
    off = first_diff(cat, base)
    print(f"P-A base blob    sha256 {sha(base)} bytes {len(base)}")
    print(f"P-A concatenated sha256 {sha(cat)} bytes {len(cat)}")
    if off is None:
        print("P-A PASS: byte-identical")
    else:
        # name the row holding the offset
        pos, where = len(head), "_head.yaml"
        for n, b in legacy:
            if off < pos + len(ledger.indent(b)):
                where = n
                break
            pos += len(ledger.indent(b))
        print(f"P-A FAIL: first differing byte offset {off} in {where}")
        ok = False
    # P-B: every fragment parses to its original mapping; order and names match the base.
    doc = yaml.safe_load(base)
    want = doc["results"]
    if len(legacy) != ledger.LEGACY_COUNT or len(want) != ledger.LEGACY_COUNT:
        print(f"P-B FAIL: {len(legacy)} legacy fragments, {len(want)} base rows, frozen {ledger.LEGACY_COUNT}")
        ok = False
    good = 0
    for i, ((n, b), r) in enumerate(zip(legacy, want), 1):
        m = yaml.safe_load(b)
        if n != ledger.legacy_name(i, r["id"]):
            print(f"P-B FAIL: position {i} file {n} != {ledger.legacy_name(i, r['id'])}")
            ok = False
        elif m != r:
            print(f"P-B FAIL: {n} parses to a different mapping")
            ok = False
        else:
            good += 1
    hd = yaml.safe_load(head + b" []\n")
    if {k: v for k, v in hd.items() if k != "results"} != {k: v for k, v in doc.items() if k != "results"}:
        print("P-B FAIL: _head.yaml mapping differs from the base header")
        ok = False
    print(f"P-B {'PASS' if good == ledger.LEGACY_COUNT and ok else 'FAIL'}: {good} of {len(want)} fragments parse to their base mapping; header mapping equal")
    ok = render_parity(base) and ok
    return 0 if ok else 1


def load_update_results():
    import importlib.util
    spec = importlib.util.spec_from_file_location("update_results", os.path.join(ROOT, "scripts", "update-results.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def render_parity(base_yaml):
    """P-C and P-D: render in normal mode into a temporary copy seeded with the base blobs."""
    import contextlib
    import difflib
    import io
    import tempfile
    ur = load_update_results()
    base_claims, base_readme = blob("CLAIMS.md"), blob("README.md")
    ok = True
    outs = []
    with tempfile.TemporaryDirectory() as t:
        for seed in [None, 1, 2, 3, 4, 5]:
            y, r, c = (os.path.join(t, f"{seed}-{n}") for n in ("results.yaml", "README.md", "CLAIMS.md"))
            for p, b in ((r, base_readme), (c, base_claims)):
                with open(p, "wb") as h:
                    h.write(b)
            argv = ["--dir", D, "--yaml", y, "--readme", r, "--claims", c]
            if seed is not None:
                argv += ["--shuffle-seed", str(seed)]
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
                rc = ur.main(argv)
            if rc != 0:
                print(f"P-C FAIL: render exit {rc}: {buf.getvalue().strip()}")
                return False
            outs.append(tuple(open(p, "rb").read() for p in (y, r, c)))
    y, r, c = outs[0]
    banner = ledger.BANNER.encode()
    print(f"P-C results.yaml sha256 {sha(y)} (base {sha(base_yaml)}); banner + base == generated: {y == banner + base_yaml}")
    if y != banner + base_yaml:
        print(f"P-C FAIL: results.yaml first differing byte {first_diff(y, banner + base_yaml)}")
        ok = False
    print(f"P-C CLAIMS.md    sha256 {sha(c)} (base {sha(base_claims)}); identical: {c == base_claims}")
    if c != base_claims:
        print(f"P-C FAIL: CLAIMS.md first differing byte {first_diff(c, base_claims)}")
        ok = False
    rl, bl = r.split(b"\n"), base_readme.split(b"\n")
    changed = [i for i in range(max(len(rl), len(bl))) if (rl[i:i + 1] != bl[i:i + 1])]
    one_stamp = (len(rl) == len(bl) and len(changed) == 1 and bl[changed[0]].startswith(b"_Last regenerated ")
                 and rl[changed[0]].decode() == ledger.stamp_line(ledger.digest(*ledger.read_fragments(D))))
    print(f"P-C README.md    sha256 {sha(r)} (base {sha(base_readme)}); lines changed: {[i + 1 for i in changed]}; only the stamp line: {one_stamp}")
    for ln in difflib.unified_diff([x.decode() for x in bl], [x.decode() for x in rl], "base/README.md", "rendered/README.md", n=0, lineterm=""):
        print("    " + ln)
    for ln in difflib.unified_diff([x.decode() for x in base_yaml.split(b"\n")[:2]], [x.decode() for x in y.split(b"\n")[:3]],
                                   "base/research/results.yaml", "rendered/research/results.yaml", n=0, lineterm=""):
        print("    " + ln)
    if not one_stamp:
        ok = False
    print(f"P-C {'PASS' if ok else 'FAIL'}")
    same = all(o == outs[0] for o in outs)
    dig = {ledger.digest(*ledger.read_fragments(D, s)) for s in (1, 2, 3, 4, 5)}
    print(f"P-D {'PASS' if same and len(dig) == 1 else 'FAIL'}: 5 shuffled enumerations (seeds 1-5) + unshuffled: "
          f"{len(set(outs))} distinct output triple(s), {len(dig)} distinct digest(s) {sorted(dig)}")
    return ok and same and len(dig) == 1


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    sys.exit({"write": write, "prove": prove}.get(cmd, lambda: (print(__doc__), 2)[1])())
