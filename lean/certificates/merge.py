# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""merge.py LINES DIR OUT [OLD]: one file of certificates (KL.Run.Proofs) for the finder's rows in DIR, behind those of the file OLD. Nothing rests on it."""
import sys, re
K, tabs, far = 44, {}, []
old = open(sys.argv[4]).read().splitlines() if sys.argv[4:] else ["0", "0", "0"]; n = int(old[0])
for r in (l.split() for l in open(sys.argv[1]).read().splitlines()[1:]):
    head, body = open(f"{sys.argv[2]}/{r[0]}-{r[11]}-{r[8]}-{r[14]}-{r[2]}-{r[4]}-{r[6]}-{r[7]}.far").read().split("FAR "); own = {}
    for l in head.splitlines():
        x = l.split()[1:]; t = tabs.setdefault(tuple(x[1:6]), [n + len(tabs), 0, x[7:]]); t[1] = max(t[1], int(x[6])); own[x[0]] = str(t[0])
    far.append(re.sub(r"=(\S+)", lambda m: str(sum(int(a) << int(b or 0) for a, b in re.findall(r"(\d+)(?:<<(\d+))?", m[1]))), re.sub(r"@(\d+)", lambda m: own[m[1]], body)))
new = [f"{' '.join(k[:4])} {x[m]} {k[4]} {m} {' '.join(x[K + 1:K + 1 + m])}" for k, (_, m, x) in tabs.items()]
open(sys.argv[3], "x").write("\n".join([str(n + len(new)), *old[1:n + 1], *new, str(int(old[n + 1]) + len(far))]) + "\n" + "".join(far) + "\n".join(old[n + 2:]) + "\n")
