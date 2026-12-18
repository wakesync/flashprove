# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Programs in plan/written.txt have its labels, and pass tests/kits.py. Only first lines move, and what names them.
The verifier takes no other file under a label.

python3 tests/labelled.py DIR
"""

import json
import shutil
import subprocess
import sys
from pathlib import Path

import row
import kit
from plan import thin

ROOT, top = Path(__file__).resolve().parent.parent, Path(sys.argv[1]).resolve()
LISTED = "proof", "ranges", "0/guard", "0/root", "0/twin"
LINKS = {"0/link": "ranges", "0/guard-link": "0/guard", "0/root-link": "0/root"}

(weights := top / "a/weights").mkdir(parents=True)
_, (model, more, _) = row.toy_weights("ten", weights), row.TOYS["ten"]
kit.plan(model, top / "a/out", lambda name, out: row.planner(model | {"settings": weights}, name, out, more, True))
kit.run(["plan.twin", top / "a/out", "0"])
sys.argv[2:] and sys.exit()  # the call below
shutil.copytree(ROOT, tree := top / "tree", symlinks=True, ignore=shutil.ignore_patterns(".git", "out", "build", "notes", "lean", "lean-spec", "readable", "deps", "*.wasm"))
(tree / "proved/out").symlink_to(ROOT / "proved/out")
names = {x: thin.unwritten(top / f"a/out/{x}.jsonl.thin") for x in LISTED}
front = lambda x: "F" * 64 * (x not in ("proof", "0/twin")) + thin.digest(x.encode())
(tree / "plan/written.txt").write_text("".join(f"{y} {front(x)} {front(x)[::-1]} toy x\n" for x, y in names.items()))
subprocess.run([sys.executable, "tests/labelled.py", top / "c", "plan"], check=True, cwd=tree)
(listed := tree / "client/src/road/labelled.txt").write_bytes(b"#\n" + subprocess.check_output([sys.executable, "-m", "plan.written", top / "c/a/out"], cwd=tree))
subprocess.run([tree / "build.sh", "verifier", "road"], check=True)
subprocess.run([sys.executable, "tests/kits.py", top / "b"], check=True, cwd=tree)

keep = "--toy", "--keep", top / "b/out/0/cpu", "--tapes", top / "b/out/0/tapes"
proofs = {"kit/proof.thin": "given/proof", "kit/ranges.thin": "given/keep/weights.proof", "kit/link.thin": "out/0/weights.link", "kit/root.thin": "given/keep/root.proof", "out/index.jsonl": "/dev/null"}
for name, proof in proofs.items():
    call, whole = [tree / "verifier/target/release/verifier", path := top / "b" / name, top / "b" / proof, *keep], path.read_bytes()
    subprocess.run(call, check=True)
    for other in whole.replace(b"\n{", b"\n {", 1), whole.replace(b"{", b'{"plan":"%s",' % (b"0" * 64), 1):
        path.write_bytes(other)
        assert b"only listed programs" in subprocess.run(call, stdout=subprocess.PIPE).stdout, f"false accept: {name}"
    path.write_bytes(whole)

for x in (*LISTED, *LINKS):
    header, own = json.loads(next(open(path := top / f"b/out/{x}.jsonl.thin"))), front(LINKS.get(x, x))
    assert header["written"] == own and header.get("index", own[::-1]).startswith(own[::-1])
    assert thin.unwritten(path) == thin.unwritten(top / f"a/out/{x}.jsonl.thin")
for x in (x for x in top.glob("a/out/**/*") if x.is_file()):
    assert x.read_bytes().partition(b"\n")[2] == (top / "b" / x.relative_to(top / "a")).read_bytes().partition(b"\n")[2], x
again = "import sys; from pathlib import Path; from plan import thin; x = Path(sys.argv[1]); thin.seal(x / 'proof.jsonl', [x / '0/tape'], [x / 'setup.jsonl'])"
before = [x.read_bytes() for x in sorted(top.glob("b/out/proof.jsonl*"))]
subprocess.run([sys.executable, "-c", again, top / "b/out"], check=True, cwd=tree)
assert before == [x.read_bytes() for x in sorted(top.glob("b/out/proof.jsonl*"))]
path, row = top / "b/out/proof.jsonl.thin", listed.read_text()
listed.write_text(row.replace(thin.digest(path.read_bytes()), "0" * 64))
subprocess.run([sys.executable, "-c", again, top / "b/out"], check=True, cwd=tree)
assert path.read_bytes() == (top / "a/out" / path.name).read_bytes()  # Its label has another file.

# With the proved verifier: other files, which name the key's own
stored = tree / "examples/stored"
own, label = {x: (stored / f"kit/{x}.thin").read_bytes() for x in ("ranges", "link", "guard-link")}, (stored / "kit/ranges.bound").read_text()[:128]
stamped = lambda x, n=0, label=label: own[x].replace(b"{", b'{"written":"%s",' % label.encode() + b" " * n, 1)
rows = ("ranges", 0, label, "program"), ("link", 0, label, "link"), ("ranges", 1, label, "link"), ("link", 1, label, "program"), ("link", 0, label[::-1], "link")
listed.write_text("#\n" + "".join(f"{thin.digest(stamped(*x[:3]))} {x[3]} {x[2]}\n" for x in rows))
subprocess.run([tree / "build.sh", "road"], check=True)
both = {x: stamped(x) for x in ("ranges", "link")}
others = [both | {x[0]: stamped(*x[:3])} for x in (*rows[2:], ("link", 2, label))] + [{x: y} for x, y in both.items()] + [both | {"link": None}]
others += ({x: y} for x, z in (("link", "guard-link"), ("guard-link", "link")) for y in (own[x].replace(b"\n{", b"\n {", 1), own[z], None))
for i, files in enumerate(({}, both, *others)):
    for x, content in (own | files).items():
        (path := stored / f"kit/{x}.thin").unlink(missing_ok=True)
        content and path.write_bytes(content)
    call = sys.executable, "check.py", stored / "kit", stored / "ids", stored / "given", "--toy", "--requests", stored / "requests"
    done = subprocess.run(call, cwd=tree, stdout=subprocess.PIPE)
    assert (done.returncode, True) == ((3, b"aren't those of" in done.stdout) if i > 1 else (0, b"with the proved verifier" in done.stdout)), f"false accept: {i}"
print("ok")
