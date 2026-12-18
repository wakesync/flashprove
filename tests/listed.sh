#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Fails if SUMS is stale. Then ./build.sh sums > SUMS makes it again.
cd "$(dirname "$0")/.."
test -s SUMS && ./build.sh sums | diff SUMS -
