# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The writer alone, with sleeps in the middle of replies: writer.py SITE WRITTEN COUNT SECONDS. WRITTEN has requests with replies, to compare."""

import json
import subprocess
import sys
import time
from itertools import islice, takewhile
from threading import Thread

sys.path.append(f"{sys.path[0]}/../..")
import own

site, written, number, seconds = sys.argv[1:5]
known, began, tokens, same = (
    {r["seed"]: r for r in islice(map(json.loads, open(written)), int(number))},
    time.time(),
    0,
    [],
)
with subprocess.Popen(
    [sys.executable, "run/write.py", "serve", site, "--sleeps"],
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    text=True,
    bufsize=1,
) as writer:

    def orders():
        for word in ["sleep", "wake", *known.values(), *["", "sleep", "wake"] * 4, ""]:
            print(json.dumps(word), file=writer.stdin) if word else time.sleep(float(seconds))
            while word in ("sleep", "wake") and done[-1] != word and writer.poll() is None:
                time.sleep(0.1)
        writer.stdin.close()

    done = [""]
    Thread(target=orders, daemon=True).start()
    for r in map(json.loads, writer.stdout):
        if "did" in r:
            done.append(r["did"])
            print(
                f"{time.time() - began:.0f} s",
                r,
                f"{tokens} tokens in {len(same)} replies, whose first {sum(same) / max(len(same), 1):.0f} are as before",
                flush=True,
            )
            tokens, same = 0, []
        else:
            tokens += len(r["reply"])
            same.append(sum(1 for _ in takewhile(lambda x: x[0] == x[1], zip(r["reply"], known[r["seed"]]["reply"]))))
print(f"{time.time() - began:.0f} s", writer.returncode, tokens, len(same), sum(same))
