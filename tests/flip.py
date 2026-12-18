# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Changes one bit in the middle of a finished file: python3 tests/flip.py FILE"""

import sys
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
import own

whole = bytearray((path := Path(sys.argv[1])).read_bytes())
whole[len(whole) // 2] ^= 1
path.write_bytes(whole)
