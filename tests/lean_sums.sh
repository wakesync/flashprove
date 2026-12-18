#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Fails if run/lean.sums is of other sources than LEAN's and those of readable/ beside it, or of another build than that in KL: tests/lean_sums.sh [LEAN]
cd "$(dirname "$0")/.."
sum=$(bash "${1:-lean}/tools/check.sh" sum) && grep -q "lean/ is $sum\.$" run/lean.sums || exit 1
grep -q "readable/ is $(bash "${1:-lean}/../readable/build.sh" sum | grep -v '  \.' | sha256sum | cut -c1-64)\.$" run/lean.sums || exit 1
test -z "$KL" || grep -q "prints $("$KL/klv" note):" run/lean.sums
