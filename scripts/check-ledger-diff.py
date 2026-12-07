#!/usr/bin/env python3
"""Check a change to research/results.d/ against the base it will merge into (issue #290).

  python3 scripts/check-ledger-diff.py                    base = merge-base of HEAD and origin/main (else HEAD~0)
  python3 scripts/check-ledger-diff.py --base REV         base = a commit
  python3 scripts/check-ledger-diff.py --base-dir DIR     base = a fragment directory (tests)
  python3 scripts/check-ledger-diff.py --dir DIR          proposed fragments (default research/results.d)

Refuses (exit 1), naming the file or row:
  - a base fragment deleted or renamed (every base filename must still exist);
  - a base row whose id changed, whose `evidence` list lost or changed an entry (appending is allowed),
    or one of whose metrics was removed, reordered, or changed its name, commit or source (appending a
    metric is allowed; the value and prose may be corrected in review, the identity may not);
  - a new legacy a* fragment (legacy rows are frozen at the migration base);
  - a new fragment whose name does not match p<NNNNN>-<id>.yaml with pr: NNNNN and id: <id>;
  - a duplicate id anywhere; any unexpected file;
  - a changed _head.yaml, unless --allow-head is given (a new hardware key is a reviewed edit).
Bootstrap: when the base has no research/results.d/ (the migration itself), the base rows are read
from the base research/results.yaml blob, and the proposed a* fragments, re-indented and concatenated
after _head.yaml, must reproduce that blob byte for byte (first differing offset reported).
CI runs the base's copy of this script when the base has one, so a PR cannot relax the rule it is
checked by. Standard library plus PyYAML.
"""
import os
import subprocess
import sys

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ledger  # noqa: E402

ROOT = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True, check=True).stdout.strip()


def git(*args, check=True):
    r = subprocess.run(["git", "-C", ROOT, *args], capture_output=True)
    if check and r.returncode:
        raise RuntimeError(f"git {' '.join(args)}: {r.stderr.decode().strip()}")
    return r


def base_from_rev(rev):
    """Return (mode, head bytes, [(name, bytes)], base aggregate bytes or None)."""
    ls = git("ls-tree", "--name-only", f"{rev}:{ledger.DIR_REL}", check=False)
    if ls.returncode == 0:
        names = ls.stdout.decode().split("\n")
        frags = []
        head = b""
        for n in sorted(x for x in names if x):
            b = git("show", f"{rev}:{ledger.DIR_REL}/{n}").stdout
            if n == ledger.HEAD:
                head = b
            elif n != ledger.DOC:
                frags.append((n, b))
        return "fragments", head, frags, None
    agg = git("show", f"{rev}:research/results.yaml").stdout
    if agg.startswith(ledger.BANNER.encode()):
        agg = agg[len(ledger.BANNER):]
    head, rows = ledger.split_aggregate(agg)
    frags = [(ledger.legacy_name(i, rid), ledger.dedent(s)) for i, (rid, s) in enumerate(rows, 1)]
    return "bootstrap", head, frags, agg


def base_from_dir(d):
    head, frags = ledger.read_fragments(d)
    return "fragments", head, frags, None


def ident(m):
    return (m.get("name"), m.get("commit"), m.get("source"))


def compare(base_frags, new_frags):
    errs = []
    new_by_name = dict(new_frags)
    base_names = {n for n, _ in base_frags}
    base_ids = {}
    for n, b in base_frags:
        old = yaml.safe_load(b)
        base_ids[old.get("id")] = n
        if n not in new_by_name:
            errs.append(f"results.d/{n}: prior row {old.get('id')!r} deleted or renamed")
            continue
        new = yaml.safe_load(new_by_name[n])
        if not isinstance(new, dict):
            errs.append(f"results.d/{n}: no longer one mapping")
            continue
        rid = old.get("id")
        if new.get("id") != rid:
            errs.append(f"results.d/{n}: prior row id {rid!r} changed to {new.get('id')!r}")
        oev, nev = list(old.get("evidence") or []), list(new.get("evidence") or [])
        if nev[: len(oev)] != oev:
            errs.append(f"{rid}: prior evidence {oev} changed to {nev} (only appending is allowed)")
        om, nm = list(old.get("metrics") or []), list(new.get("metrics") or [])
        for i, m in enumerate(om):
            if i >= len(nm):
                errs.append(f"{rid}.{m.get('name')}: prior metric removed")
            elif ident(nm[i]) != ident(m):
                a, b = ident(m), ident(nm[i])
                what = [k for k, x, y in zip(("name", "commit", "source"), a, b) if x != y]
                errs.append(f"{rid}.{m.get('name')}: prior metric {'/'.join(what)} changed ({a} -> {b})")
    seen = {}
    for n, b in new_frags:
        if n in base_names:
            m = yaml.safe_load(b)
        else:
            if ledger.LEGACY_RE.match(n):
                errs.append(f"results.d/{n}: new legacy a* fragment; new rows use p<NNNNN>-<id>.yaml")
            try:
                m = yaml.safe_load(b)
            except yaml.YAMLError as e:
                errs.append(f"results.d/{n}: YAML error {e}")
                continue
            if isinstance(m, dict) and m.get("id") in base_ids:
                errs.append(f"results.d/{n}: id {m.get('id')!r} already belongs to prior row {base_ids[m.get('id')]}")
        rid = m.get("id") if isinstance(m, dict) else None
        if rid in seen:
            errs.append(f"results.d/{n}: duplicate id {rid!r} (also {seen[rid]})")
        seen[rid] = n
    lay, _ = ledger.layout_errors(new_frags)
    errs.extend(e for e in lay if "duplicate id" not in e)
    return errs


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv

    def opt(name, default=None):
        return argv[argv.index(name) + 1] if name in argv else default
    new_dir = opt("--dir", os.path.join(ROOT, ledger.DIR_REL))
    try:
        if opt("--base-dir"):
            mode, bhead, bfrags, bagg = base_from_dir(opt("--base-dir"))
            where = "base dir"
        else:
            rev = opt("--base")
            if rev is None:
                up = "origin/main" if git("rev-parse", "--verify", "-q", "origin/main", check=False).returncode == 0 else "HEAD"
                rev = git("merge-base", "HEAD", up).stdout.decode().strip()
            mode, bhead, bfrags, bagg = base_from_rev(rev)
            where = f"base {rev[:12]}"
        nhead, nfrags = ledger.read_fragments(new_dir)
    except (ledger.LedgerError, RuntimeError, OSError) as e:
        print("check-ledger-diff: FAIL", *str(e).splitlines(), sep="\n  ", file=sys.stderr)
        return 1
    errs = compare(bfrags, nfrags)
    if mode == "bootstrap":
        legacy = [(n, b) for n, b in nfrags if ledger.LEGACY_RE.match(n)]
        cat = nhead + b"".join(ledger.indent(b) for _, b in legacy)
        if cat != bagg:
            off = next((i for i, (x, y) in enumerate(zip(cat, bagg)) if x != y), min(len(cat), len(bagg)))
            errs.append(f"bootstrap parity: legacy fragments differ from the base results.yaml blob at byte {off}")
    elif nhead != bhead and "--allow-head" not in argv:
        # a new hardware key is a legitimate edit; it is refused here so the review sees it and reruns
        # with --allow-head (no other rule is relaxed by that flag)
        errs.append("results.d/_head.yaml changed: rerun with --allow-head after review of the schema/hardware edit")
    if errs:
        print(f"check-ledger-diff: FAIL ({where}, {mode})", *errs, sep="\n  ", file=sys.stderr)
        return 1
    added = sorted(set(n for n, _ in nfrags) - set(n for n, _ in bfrags))
    print(f"check-ledger-diff: ok ({where}, {mode}; {len(bfrags)} prior rows kept with ids, evidence and metric "
          f"identities; {len(added)} new: {', '.join(added) if added else 'none'})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
