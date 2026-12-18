# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Serves the page to this machine, with the two headers that threads need: python3 client/page.py [PORT]
It answers only to 127.0.0.1 and localhost.
"""

import re
import sys
from functools import partial
from http.server import SimpleHTTPRequestHandler, test
from pathlib import Path


class Isolated(SimpleHTTPRequestHandler):
    def send_head(self):
        if not re.fullmatch(r"(127\.0\.0\.1|localhost)(:\d+)?", self.headers.get("Host", "")):  # Another name can be another site's.
            return self.send_error(403)
        if re.fullmatch(r"/((out/)?\w+\.(mjs|wasm|sums)|out/\w+(\.\w+)?/(plan|\w+\.program))?(\?\w*)?", self.path):
            return super().send_head()
        self.send_error(404)

    def end_headers(self):
        self.send_header(
            "Content-Security-Policy", "default-src 'self' 'unsafe-inline' 'wasm-unsafe-eval'; frame-ancestors 'none'"
        )
        self.send_header("Cross-Origin-Opener-Policy", "same-origin")
        self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
        self.send_header("Cache-Control", "no-store")
        super().end_headers()


test(
    partial(Isolated, directory=Path(__file__).parent),
    port=int(sys.argv[1]) if sys.argv[1:] else 8000,
    bind="127.0.0.1",
)
