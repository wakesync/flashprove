"""Fragment store for the results ledger (issue #290, option A).

research/results.d/ is canonical; research/results.yaml, CLAIMS.md and the README results block
are generated from it by scripts/update-results.py.

  _head.yaml            schema_version, hardware and the header comments; ends with "results:\n"
  a<NNN>-<id>.yaml      a legacy row, NNN its 1-based position in the ledger at the migration base
  p<NNNNN>-<id>.yaml    a row added by PR NNNNN (zero padded), whose mapping has pr: NNNNN

A fragment holds one mapping, written at column 0. The aggregate is _head.yaml followed by every row
fragment in code-point filename order, each re-indented as a list item ("  - " before the first line,
four spaces before every other non-empty line). Legacy fragments carry their original separator (or,
for two rows, the lack of one) verbatim; before a p* fragment the generator adds one empty line if the
text so far does not already end in one. Standard library plus PyYAML.
"""
import hashlib
import os
import random
import re

import yaml

DIR_REL = os.path.join("research", "results.d")
HEAD = "_head.yaml"
DOC = "README.md"  # documentation only; never read by the generator
LEGACY_RE = re.compile(r"^a(\d{3})-([a-z0-9][a-z0-9.-]*)\.yaml$")
PR_RE = re.compile(r"^p(\d{5})-([a-z0-9][a-z0-9.-]*)\.yaml$")
BANNER = ("# GENERATED FILE: rendered by scripts/update-results.py from research/results.d/ "
          "(one file per result); do not edit by hand.\n")
DIGEST_TAG = b"flashprove-ledger-v1"
MIGRATION_BASE = "91ea6241fc7275968a2de1f954615e04ec940e94"
LEGACY_COUNT = 93


class LedgerError(Exception):
    pass


def stamp_line(digest):
    return f"_Last regenerated from `research/results.d/`, ledger digest `sha256:{digest}` (flashprove-ledger-v1)._"


def list_fragments(d, shuffle_seed=None):
    """Return (head_name, [row filenames]) in code-point order. shuffle_seed permutes the raw
    directory listing first (determinism test); the result must not depend on it."""
    names = os.listdir(d)
    if shuffle_seed is not None:
        random.Random(shuffle_seed).shuffle(names)
    rows = []
    errs = []
    for n in names:
        if n in (HEAD, DOC):
            continue
        if LEGACY_RE.match(n) or PR_RE.match(n):
            rows.append(n)
        else:
            errs.append(f"results.d/{n}: not _head.yaml, README.md, a<NNN>-<id>.yaml or p<NNNNN>-<id>.yaml")
    if HEAD not in names:
        errs.append("results.d/_head.yaml missing")
    if errs:
        raise LedgerError("\n".join(errs))
    return HEAD, sorted(rows)


def read_fragments(d, shuffle_seed=None):
    head, rows = list_fragments(d, shuffle_seed)
    with open(os.path.join(d, head), "rb") as h:
        hb = h.read()
    out = []
    for n in rows:
        with open(os.path.join(d, n), "rb") as h:
            out.append((n, h.read()))
    return hb, out


def indent(frag):
    """Fragment bytes (mapping at column 0) -> list-item slice bytes."""
    lines = frag.split(b"\n")
    res = []
    for i, ln in enumerate(lines):
        if i == 0:
            res.append(b"  - " + ln)
        elif ln == b"":
            res.append(ln)
        else:
            res.append(b"    " + ln)
    return b"\n".join(res)


def dedent(slc):
    """List-item slice bytes -> fragment bytes. Exact inverse of indent on ledger slices."""
    lines = slc.split(b"\n")
    res = []
    for i, ln in enumerate(lines):
        if i == 0:
            if not ln.startswith(b"  - "):
                raise LedgerError(f"slice does not start with '  - ': {ln[:40]!r}")
            res.append(ln[4:])
        elif ln == b"":
            res.append(ln)
        else:
            if not ln.startswith(b"    "):
                raise LedgerError(f"row line not indented by four spaces: {ln[:40]!r}")
            res.append(ln[4:])
    out = b"\n".join(res)
    if indent(out) != slc:
        raise LedgerError("dedent is not reversible for this slice")
    return out


def split_aggregate(data):
    """Split a results.yaml (no banner) into (head bytes, [(id, slice bytes)])."""
    marker = b"\nresults:\n"
    k = data.find(marker)
    if k < 0:
        raise LedgerError("no 'results:' line")
    head, body = data[: k + len(marker)], data[k + len(marker):]
    starts = [m.start() for m in re.finditer(rb"(?m)^  - id: ", body)]
    if not starts or starts[0] != 0:
        raise LedgerError("rows do not start right after 'results:'")
    out = []
    for i, s in enumerate(starts):
        e = starts[i + 1] if i + 1 < len(starts) else len(body)
        slc = body[s:e]
        rid = yaml.safe_load(dedent(slc)).get("id")
        out.append((rid, slc))
    return head, out


def legacy_name(pos, rid):
    return f"a{pos:03d}-{rid}.yaml"


def assemble(head, frags):
    """head bytes + [(name, fragment bytes)] -> aggregate bytes without banner."""
    out = bytearray(head)
    for name, fb in frags:
        if PR_RE.match(name) and not out.endswith(b"\n\n"):
            out += b"\n"
        out += indent(fb)
    return bytes(out)


def digest(head, frags):
    h = hashlib.sha256()
    h.update(DIGEST_TAG + b"\n")
    for name, fb in [(HEAD, head), *frags]:
        h.update(name.encode() + b"\n" + str(len(fb)).encode() + b"\n" + fb)
    return h.hexdigest()


def layout_errors(frags):
    """Filename / mapping agreement for every row fragment. Returns (errors, parsed rows in order)."""
    errs = []
    rows = []
    seen = {}
    for name, fb in frags:
        try:
            m = yaml.safe_load(fb)
        except yaml.YAMLError as e:
            errs.append(f"results.d/{name}: YAML error: {e}")
            continue
        if not isinstance(m, dict):
            errs.append(f"results.d/{name}: not one mapping")
            continue
        rid = m.get("id")
        lm, pm = LEGACY_RE.match(name), PR_RE.match(name)
        fid = (lm or pm).group(2)
        if rid != fid:
            errs.append(f"results.d/{name}: filename id {fid!r} != mapping id {rid!r}")
        if pm:
            num = int(pm.group(1))
            if m.get("pr") != num:
                errs.append(f"results.d/{name}: filename PR {num} != mapping pr {m.get('pr')!r} (null pr is only for legacy a* rows)")
            if not fb.endswith(b"\n") or fb.endswith(b"\n\n"):
                errs.append(f"results.d/{name}: a p* fragment must end with exactly one newline")
        if lm and not 1 <= int(lm.group(1)) <= LEGACY_COUNT:
            errs.append(f"results.d/{name}: legacy position outside 1..{LEGACY_COUNT}; new rows use p<NNNNN>-<id>.yaml")
        if rid in seen:
            errs.append(f"results.d/{name}: duplicate id {rid!r} (also in {seen[rid]})")
        seen[rid] = name
        rows.append(m)
    return errs, rows


def render_yaml(d, shuffle_seed=None):
    """Return (aggregate bytes with banner, doc, digest, frags)."""
    head, frags = read_fragments(d, shuffle_seed)
    errs, _ = layout_errors(frags)
    if errs:
        raise LedgerError("\n".join(errs))
    body = assemble(head, frags)
    return BANNER.encode() + body, yaml.safe_load(body), digest(head, frags), frags
