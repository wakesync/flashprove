# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The page allows toys by a box alone, and its server answers to this machine's names alone: python3 tests/served.py"""

import re
import subprocess
import sys
from http.client import HTTPConnection
from pathlib import Path

client = Path(__file__).resolve().parent.parent / "client"
page = (client / "index.html").read_text()
assert "toy: form.toy.checked }" in page and '<input name="toy" type="checkbox" autocomplete="off">' in page and "location" not in page
with subprocess.Popen([sys.executable, "-u", client / "page.py", "0"], stdout=subprocess.PIPE, text=True) as server:
    try:
        port = re.search(r"port (\d+)", server.stdout.readline())[1]
        names = {"127.0.0.1": 200, "localhost": 200, "example.org": 403, "localhost.example.org": 403, "127.0.0.1.example.org": 403, "": 403}
        for way in "GET", "HEAD":
            for name, code in names.items():
                (call := HTTPConnection("127.0.0.1", port, timeout=60)).request(way, "/check.mjs", headers={"Host": f"{name}:{port}"})
                assert call.getresponse().status == code, name
    finally:
        server.terminate()
print("ok")
