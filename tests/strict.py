# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One-time proofs in bf16 with the fix strict (statement/FIXES.md, section 4), on made-up weights. They must fail for other models of the frame.

python3 tests/strict.py [thin] [paired | mixed] [free] [K/N]

mixed is for functions/hybrid (spec/MIXED.md, section 5). With free the fix is left out, and the frame takes them all. K/N takes every N-th case from the K-th on.
"""

import json
import shutil
import sys
from pathlib import Path
from unittest.mock import patch

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests"), str(ROOT / "tests/long")
import exact
from functions.exact.frame import Filler, pieces
from plan import first_visit
from plan.first_visit import VERIFIER, run
from statement.fixed import STRICT

FRAME = {"width": 256, "heads": 8, "sources": 4, "everywhere": True, "ends": {"lines": 256, "at_once": 1}}


def main(fix, more, cases, sizes):
    """The fix that free leaves out, further fixes, and the model's sizes. A case has other files, or other sizes."""

    def says():
        options = "--test-keys", "--keep", out / "keep", "--weights", out
        run(ROOT / "tests/commit.py", out / "setup", out / "proof", *options)
        if thin and not (out / "once.seal").exists():
            shutil.rmtree(out / "own", ignore_errors=True)
            first_visit.sealed(out / "once", out / "tapes", out / "own", ROOT / "cpu/prove")
        run(ROOT / "cpu/prove", out / "once", out / "proof", *options, *["--index", out / "own"] * thin)
        read = ("--tapes", out / "tapes") if thin else ("--keep", out / "keep")
        print(last := run(VERIFIER, f"{out}/once{'.thin' * thin}", out / "proof", "--toy", *read, ends=(0, 1)).splitlines()[-1])
        return "YES" in last

    def filled(model, fixes):
        model = {"layers": 4 if paired else 2, "width": 192, "heads": 6, "sources": 3, "vocabulary": 200} | sizes | model
        if paired:
            config = far_tokens.write(out, far_tokens.SMALL | TOY | FRAME | {"safeguard": None, "fixes": fixes, "model": model}, "usual")
        elif mixed:
            config = hybrid.SMALL | FRAME | {"kinds": model.pop("kinds", ["M*GE"] * 3), "idle": True, "tenants": True, "fixes": fixes}
            hybrid.write_weights(config | {"model": model}, out, exact.KINDS["usual"])
        else:
            exact.write_weights(config := exact.SMALL | FRAME | {"layers": 3, "fixes": fixes, "model": model}, out, exact.KINDS["usual"])
        return {key: x for key, x in config.items() if key not in ("fixes", "model")}

    def one_entry(name, lines, length, at):
        """A file in the place of the tensor, with one entry that isn't 0."""
        laid = json.loads((out / "private.json").read_text())
        blocks = len(laid["config"]["padding"][name]["blocks"])
        laid["config"]["padding"][name] |= {"file": name, "at": 0, "gap": 0, "own": [lines, 2 * length], "blocks": [*range(blocks)]}
        return {"private.json": np.frombuffer(json.dumps(laid).encode(), np.uint8), name: pieces(np.arange(blocks * lines * length) == at)}

    thin, paired, mixed, free = (x in sys.argv for x in ("thin", "paired", "mixed", "free"))
    first, step = next((map(int, x.split("/")) for x in sys.argv[1:] if "/" in x), (1, 1))
    whole = {"rotary": [{"base": 500000}], "strict": [*STRICT]} | more
    fixes, part = {key: x for key, x in whole.items() if key != fix or not free}, slice(first - 1, None, step)
    out, Batch, Once = ROOT / f"out/{fix}{'-paired' * paired}{'-mixed' * mixed}{'-thin' * thin}{'-free' * free}{part.start}", exact.Exact, exact.Once
    if paired:
        import far_tokens
        from functions.far.once import Once
        from functions.far.rules import TOY, Far as Batch
    if mixed:
        import hybrid
        from hybrid import Hybrid as Batch, Once
    config = filled({}, whole)
    (F := Batch(config, fixes=fixes).run()).finish(out / "program", setup=out / "setup")
    assert fix == "strict" or "audit passed" in (report := F.report()), report
    write = lambda **more: Once(config, fixes=fixes, **more).run()
    if thin:
        first_visit.fitted(out / "once", out / "tapes", lambda env: write(thin=env["THIN"]).finish(out / "once"))
    else:
        (F := write()).finish(out / "once")
        assert "audit passed" in (report := F.report()), report
    assert says()
    if fix != "strict" and not (thin or paired or part.start):
        run(sys.executable, ROOT / "tests/prove.py", out, out / "out", ROOT / "cpu/prove", "--model", ROOT / f"functions/{'hybrid' if mixed else 'exact'}/model.py")
        assert "YES" in run(VERIFIER, out / "program", out / "out/batch.proof", "--toy", *(y for x in ("keep", "receipts") for y in ("--" + x, out / "out" / x)))
    norms = [f"layer{i}/numbers{j}" for i in range(4 if paired else 3) for j in "12" if (out / f"layer{i}/numbers{j}").exists()] + ["last/numbers"]
    for why, files, good in [*cases(whole, one_entry, norms)][:: 3 if thin else 1][part]:
        kept = {name: (out / name).read_bytes() for name in files if (out / name).exists()}
        if resized := not kept:  # The tests on a whole model stand aside.
            with patch.object(Filler, "unlike", lambda _: []):
                filled(files, whole)
        for name, x in () if resized else files.items():
            (out / name).parent.mkdir(parents=True, exist_ok=True)
            x.tofile(out / name)
        print(why, flush=True)
        assert says() == (good or free and not (paired and "whole group" in why)), why
        resized and filled({}, whole)
        for name, x in kept.items():
            (out / name).write_bytes(x)


def cases(fixes, one_entry, norms):
    sources, heard = lambda *x: pieces(np.eye(4)[[*x]]), "heard" if "paired" in sys.argv else "sources"
    if "mixed" in sys.argv:
        return (
            ("the scan past the width", one_entry("layer0/rest/scan_out", 256, 256, 192 * 256), False),
            ("an idle scan past it", one_entry("layer1/rest/scan_out", 256, 256, 255 * 256), False),
            ("the latent past it", one_entry("layer1/mlp/latent_out", 256, 128, 200 * 128), False),
            ("the shared expert past it", one_entry("layer0/mlp/shared_down", 256, 256, 192 * 256 + 9), False),
            ("idle experts past it", one_entry("layer0/mlp/routed_down", 128, 256, 192), False),
            ("another width of a group", {"layer0/scan_numbers": pieces([64, 1e-3], 4)}, False),
            ("another epsilon there", {"layer0/scan_numbers": pieces([128, 1e-2], 4)}, True),
            ("an idle scan within the width", one_entry("layer1/rest/scan_out", 256, 256, 191 * 256), True),
            ("an idle router beside the word dense", one_entry("layer0/rest/router", 1, 256, 3), False),
            ("other groups", {"layer1/sources": sources(0, 0, 1, 1, 2, 2, 3, 3)}, False),
        )
    return (
        ("a dense layer routes", one_entry("layer0/rest/router", 1, 256, 300), False),
        ("experts without their share", {"layer1/dense": pieces([1] * 8)}, False),
        ("a router of zeros", one_entry("layer1/rest/router", 1, 256, -1) | {"layer1/dense": pieces([1] * 8)}, True),
        ("other groups", dict.fromkeys(("layer1/sources", f"layer1/{heard}"), sources(0, 0, 1, 1, 2, 2, 3, 3)), False),
        ("another K in one layer", dict.fromkeys(("layer1/sources", f"layer1/{heard}"), sources(0, 1, 2, 3, 0, 1, 2, 3)), False),
        ("a head past the last whole group", one_entry("layer1/rest/o", 256, 1024, 6 * 128), False),
        ("dead heads read any source", {"layer1/sources": sources(0, 1, 2, 0, 1, 2, 1, 1)}, True),
        ("another epsilon", {"layer1/numbers2": pieces([192, 1e-2], 4)}, False),
        ("another width in one norm", {"last/numbers": pieces([191, 192e-5], 4)}, False),
        ("a width under the stream's", dict.fromkeys(norms, pieces([191, 192e-5], 4)), False),
        ("a width that isn't whole", dict.fromkeys(norms, pieces([192.5, 192e-5], 4)), False),
        ("a larger width", dict.fromkeys(norms, pieces([200, 1e-2], 4)), True),
        ("o past the width", one_entry("layer0/rest/o", 256, 1024, 192 * 1024), False),
        ("down past the width", one_entry("layer1/mlp/down", 256, 128, 255 * 128 + 5), False),
        ("an expert past the width", one_entry("layer1/mlp/routed_down", 128, 256, 3 * 128 * 256 + 192), False),
        ("the embedding past the width", one_entry("embedding/lines", 256, 256, 255), False),
        ("an expert within the width", one_entry("layer1/mlp/routed_down", 128, 256, 191), True),
        *((f"{h} heads on {k}", dict(width=256, heads=h, sources=k), True) for h, k in ((8, 4), (2, 2), (3, 1), (8, 1), (4, 4), (3, 3), (8, 2))),
    )


if __name__ == "__main__":
    main("strict", {}, cases, dict(blocks="ME*E") if "mixed" in sys.argv else {})
    print("ok")
