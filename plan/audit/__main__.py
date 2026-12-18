# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""python3 -m plan.audit PROGRAM..."""

import sys

from plan.audit import audit, together

print(report := together(sys.argv[1:]) if sys.argv[2:] else audit(sys.argv[1]))
sys.exit("FAILS" in report)
