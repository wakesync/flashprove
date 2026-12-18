# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Sorts a request by its text alone, for the running alarm. Its numbers were set on another function of Llama 4 Maverick."""

import re

ENGLISH = "the of and to a in is that it for as with be on are this you or by not".split()
KINDS = {
    -185: "repeat list extract count each",
    82: "write story poem essay email letter draft describe",
    -80: "solve calculate prove equation integral compute probability theorem derivative",
}
THIN = "\u0590-\u109f\u1200-\u139f\u1780-\u17ff\ufb1d-\ufdff\ufe70-\ufeff"
OTHER = "A-Za-z\u00c0-\u024f\u0370-\u058f\u10a0-\u11ff\u1e00-\u1fff\u3040-\u30ff\u3400-\u9fff\uac00-\ud7af\uf900-\ufaff\U00020000-\U0003ffff"


def band(text):
    text = text.lstrip("\n")
    words = [re.sub("[A-Z]", lambda x: x[0].lower(), word.strip(".,;:!?()\"'")) for word in text.split()]
    count, share = lambda signs: len(re.findall(f"[{signs}]", text)), lambda a, b, most: min(1024 * a // (b or 1), most)
    total = (
        -2253 * share(sum(word in ENGLISH for word in words), len(words), 256)
        - 3158 * share(count(re.escape("{}[]<>=;_\\/|#&*+`$@^~%")), len(text), 154)
        - 9682 * share(count("\n"), len(text), 51)
        + 447 * share(count(THIN), count(THIN + OTHER), 1024)
        - 1458 * share(count("0-9"), len(text), 102)
        + sum(1024 * x for x, own in KINDS.items() if {*words} & {*own.split()})
    )
    return min(max((1210 + total // 1024) // 205, 0), 11)
