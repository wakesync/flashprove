#!/usr/bin/env python3
"""Check research/coverage/inventory.yaml against the tree: it fails when a cited site disappears.

Fails (exit 1) if:
  - the inventory's declared `kinds` or `categories` differ from the four kinds and four categories
    fixed in this file (the inventory cannot widen its own schema);
  - a row lacks a field, or has an unknown category, kind or scope, or a duplicate id;
  - a row has no site, a site's symbol is shorter than MIN_SYMBOL characters, a site's file is
    missing, or its symbol no longer occurs in the file;
  - a prover_only or not_enforced row is not listed in any open gap, or a gap names an unknown row;
  - a plain gap (an id not starting with G-OB) names a row that is not prover_only or not_enforced
    (only the open-obligation entries G-OB* may name proof or validation rows);
  - an open-obligation group fixed in OBLIGATIONS below (G-OB1, G-OB2, G-OB3) is missing, or lacks one
    of the rows fixed for it, or one of those rows is missing or of another kind than fixed here
    (review of PR #97: deleting G-OB2, or dropping OUT-09 from it, used to pass);
  - a directory under research/operators/ is neither cited by some row's site nor listed, with a
    reason, under `excluded`; or an `excluded` entry names a directory that does not exist;
  - (issue #290) a row id that is not one of the numeric ids frozen in FROZEN_IDS below (the inventory
    at main 91ea6241) and does not have the form <PREFIX>-R-<dir> (PREFIX one of OP, RR, IS, OUT),
    where <dir> is a directory under research/operators/ and the row's first site is a file in it.
    New numeric ids collided when lanes ran in parallel; a slug named after the operator directory
    cannot. Existing rows keep their ids (none is renumbered), and a frozen id may not be reused for
    a row whose first site moved to another research directory.
Prints counts by category and kind, and with --json writes them as JSON.

What it does not check: that a row's kind is right. A row moved from verifier_validation to
proof_constraint, a site whose code was disabled but kept its text, or a row that lost one of two
sites all pass. OBLIGATIONS pins the rows known today; a new row that compares with a caller-stated
value is not required to join G-OB2 until it is added to OBLIGATIONS here. The kind is a reviewer's reading, and a review must challenge it.

Usage: python3 research/coverage/check_inventory.py [--inventory PATH] [--root DIR] [--json OUT]
Standard library plus PyYAML (the same dependency as scripts/update-results.py).
"""
import argparse
import collections
import json
import os
import re
import sys

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
NEEDED = ("id", "category", "scope", "element", "relation", "enforcement", "sites")
# The schema is fixed here, not read from the inventory (review of PR #97: an inventory that declared
# a fifth kind used to pass).
KINDS = ("proof_constraint", "verifier_validation", "prover_only", "not_enforced")
CATEGORIES = ("operator", "range_rounding", "input_state", "output")
SCOPES = ("shipped", "research")
GAP_KINDS = ("prover_only", "not_enforced")
# Open obligations whose membership the inventory cannot weaken (review of PR #97, opus round 2).
# Each row must be in the group and have the kind given here. G-OB2 holds the checks that bind only
# if the caller states the value itself (commitment, policy, range, reply length, the reply's y).
OBLIGATIONS = {
    "G-OB1": {"RR-04": "verifier_validation", "RR-08": "verifier_validation"},
    "G-OB2": {"IS-01": "verifier_validation", "IS-08": "verifier_validation",
              "OUT-05": "verifier_validation", "OUT-06": "verifier_validation",
              "OUT-09": "verifier_validation"},
    "G-OB3": {"OP-01": "proof_constraint", "OP-05": "proof_constraint",
              "OP-14": "proof_constraint", "RR-03": "proof_constraint"},
}
# Numeric row ids as of the migration base (main 91ea6241fc7275968a2de1f954615e04ec940e94, issue #290).
# Frozen: no id is added here; new rows use NEW_ID_RE.
FROZEN_IDS = frozenset("""
OP-01 OP-02 OP-03 OP-04 OP-05 OP-06 OP-07 OP-08 OP-09 OP-10 OP-11 OP-12 OP-13 OP-14 OP-15
OP-R1 OP-R2 OP-R3 OP-R4 OP-R5 OP-R6 OP-R7 OP-R8 OP-R9 OP-R10 OP-R11 OP-R12 OP-R13 OP-R14 OP-R15
OP-R16 OP-R17 OP-R18 OP-R19 OP-R20 OP-R21 OP-R22 OP-R23
RR-01 RR-02 RR-03 RR-04 RR-05 RR-06 RR-07 RR-08 RR-09 RR-10 RR-11 RR-12 RR-13 RR-14 RR-15 RR-16
RR-17 RR-18 RR-19 RR-20 RR-21 RR-R1 RR-R2 RR-R3 RR-R4 RR-R5 RR-R6
IS-01 IS-02 IS-03 IS-04 IS-05 IS-06 IS-07 IS-08 IS-09 IS-10 IS-11 IS-12 IS-13 IS-14 IS-15 IS-16
IS-17 IS-18 IS-19 IS-20 IS-21 IS-22 IS-23 IS-24 IS-25 IS-26 IS-27 IS-28 IS-29 IS-30
OUT-01 OUT-02 OUT-03 OUT-04 OUT-05 OUT-06 OUT-07 OUT-08 OUT-09
""".split())
NEW_ID_RE = re.compile(r"^(OP|RR|IS|OUT)-R-([a-z0-9_]+)$")
MIN_ROWS = 40
MIN_SYMBOL = 12
RESEARCH_DIR = "research/operators"


def check(inv, root):
    faults = []
    if list(inv.get("kinds") or []) != list(KINDS):
        faults.append("declared kinds %r differ from the checker's %r" % (inv.get("kinds"), list(KINDS)))
    if list(inv.get("categories") or []) != list(CATEGORIES):
        faults.append("declared categories %r differ from the checker's %r" % (inv.get("categories"), list(CATEGORIES)))
    rows = inv.get("rows") or []
    ids = set()
    kind_of = {}
    texts = {}
    cited_files = set()
    for r in rows:
        rid = r.get("id", "?")
        for k in NEEDED:
            if k not in r or r[k] in (None, "", []):
                faults.append("%s: field %s missing or empty" % (rid, k))
        if rid in ids:
            faults.append("%s: duplicate id" % rid)
        ids.add(rid)
        if rid not in FROZEN_IDS:
            m = NEW_ID_RE.match(str(rid))
            first = ((r.get("sites") or [{}])[0] or {}).get("file") or ""
            if not m:
                faults.append("%s: new row id is not <PREFIX>-R-<research/operators dir>; numeric ids are frozen "
                              "at main 91ea6241 (issue #290)" % rid)
            elif not first.startswith(RESEARCH_DIR + "/" + m.group(2) + "/"):
                faults.append("%s: first site %r is not under %s/%s/ (the directory the id names)"
                              % (rid, first, RESEARCH_DIR, m.group(2)))
            elif not os.path.isdir(os.path.join(root, RESEARCH_DIR, m.group(2))):
                faults.append("%s: %s/%s is not a directory" % (rid, RESEARCH_DIR, m.group(2)))
        kind_of[rid] = r.get("enforcement")
        if r.get("category") not in CATEGORIES:
            faults.append("%s: unknown category %r" % (rid, r.get("category")))
        if r.get("enforcement") not in KINDS:
            faults.append("%s: unknown enforcement kind %r" % (rid, r.get("enforcement")))
        if r.get("scope") not in SCOPES:
            faults.append("%s: unknown scope %r" % (rid, r.get("scope")))
        for s in r.get("sites") or []:
            f, sym = s.get("file"), s.get("symbol")
            if not f or not sym:
                faults.append("%s: a site lacks file or symbol" % rid)
                continue
            cited_files.add(f)
            if len(sym) < MIN_SYMBOL:
                faults.append("%s: symbol %r is shorter than %d characters" % (rid, sym, MIN_SYMBOL))
            path = os.path.join(root, f)
            if path not in texts:
                try:
                    with open(path, encoding="utf-8", errors="replace") as h:
                        texts[path] = h.read()
                except OSError:
                    texts[path] = None
            if texts[path] is None:
                faults.append("%s: file %s is missing" % (rid, f))
            elif sym not in texts[path]:
                faults.append("%s: symbol %r no longer occurs in %s" % (rid, sym, f))
    if len(rows) < MIN_ROWS:
        faults.append("only %d rows, fewer than %d" % (len(rows), MIN_ROWS))
    in_gap = set()
    gap_rows = {str(g.get("id")): list(g.get("rows") or []) for g in inv.get("open_gaps") or []}
    for gid, fixed in OBLIGATIONS.items():
        if gid not in gap_rows:
            faults.append("open obligation %s is missing" % gid)
            continue
        for rid, kind in fixed.items():
            if rid not in gap_rows[gid]:
                faults.append("open obligation %s no longer names %s" % (gid, rid))
            if rid not in kind_of:
                faults.append("open obligation %s: fixed row %s is not in the inventory" % (gid, rid))
            elif kind_of[rid] != kind:
                faults.append("open obligation %s: %s is %s, fixed as %s" % (gid, rid, kind_of[rid], kind))
    for g in inv.get("open_gaps") or []:
        gid = str(g.get("id"))
        if not g.get("text") or not g.get("rows"):
            faults.append("gap %s: text or rows missing" % gid)
        for rid in g.get("rows") or []:
            if rid not in ids:
                faults.append("gap %s: unknown row %s" % (gid, rid))
            elif not gid.startswith("G-OB") and kind_of.get(rid) not in GAP_KINDS:
                faults.append("gap %s: names %s, which is %s; a plain gap names only prover_only or not_enforced rows"
                              % (gid, rid, kind_of.get(rid)))
            in_gap.add(rid)
    for r in rows:
        if r.get("enforcement") in GAP_KINDS and r.get("id") not in in_gap:
            faults.append("%s: %s but in no open gap" % (r.get("id"), r.get("enforcement")))
    # Research directories: each one is cited or excluded with a reason.
    excluded = {}
    for e in inv.get("excluded") or []:
        p, why = e.get("path"), e.get("reason")
        if not p or not why:
            faults.append("excluded entry %r: path or reason missing" % e)
            continue
        if not os.path.isdir(os.path.join(root, p)):
            faults.append("excluded %s: no such directory" % p)
        excluded[p.rstrip("/")] = why
    rdir = os.path.join(root, RESEARCH_DIR)
    research_dirs = sorted(d for d in os.listdir(rdir) if os.path.isdir(os.path.join(rdir, d))) if os.path.isdir(rdir) else []
    uncovered = []
    for d in research_dirs:
        p = RESEARCH_DIR + "/" + d
        if p in excluded:
            continue
        if not any(f.startswith(p + "/") for f in cited_files):
            uncovered.append(p)
            faults.append("%s: no row cites it and it is not under excluded" % p)
    counts = {
        "rows": len(rows),
        "sites": sum(len(r.get("sites") or []) for r in rows),
        "by_kind": dict(collections.Counter(r.get("enforcement") for r in rows)),
        "by_category": dict(collections.Counter(r.get("category") for r in rows)),
        "by_scope_kind": dict(collections.Counter("%s/%s" % (r.get("scope"), r.get("enforcement")) for r in rows)),
        "open_gaps": len(inv.get("open_gaps") or []),
        "rows_in_gaps": len(in_gap),
        "research_dirs": len(research_dirs),
        "research_dirs_excluded": len([d for d in research_dirs if RESEARCH_DIR + "/" + d in excluded]),
    }
    return faults, counts


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--inventory", default=os.path.join(HERE, "inventory.yaml"))
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--json")
    a = ap.parse_args(argv)
    with open(a.inventory, encoding="utf-8") as h:
        inv = yaml.safe_load(h)
    faults, counts = check(inv, a.root)
    for f in faults:
        print("FAULT: " + f)
    print(json.dumps(counts, sort_keys=True))
    if a.json:
        if os.path.exists(a.json):
            print("refusing to overwrite " + a.json)
            return 2
        with open(a.json, "w", encoding="utf-8") as h:
            json.dump({"faults": faults, "counts": counts, "ok": not faults}, h, indent=1, sort_keys=True)
            h.write("\n")
    print("inventory: %s" % ("ok" if not faults else "%d faults" % len(faults)))
    return 0 if not faults else 1


if __name__ == "__main__":
    sys.exit(main())
