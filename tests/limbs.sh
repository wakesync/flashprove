#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# tests/limbs.sh cpu OUT plans some cases and proves them on the CPU. tests/limbs.sh gpu OUT PROVER [options] compares.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -e
export PROVE_REPLACES=1
for case in "2 1 wild" "1 32 mixed --padded" "2 4 wild --padded --cosets 4" "1 32 largest"; do
  read -r cards size values more <<< "$case"
  dir=$(python3 own.py --scratch "${2:?}")/$size-$values
  if [ $1 = cpu ]; then
    python3 tests/limbs.py $dir --cards $cards --size $size --values $values $more
    python3 tests/prove.py $dir $dir/cpu cpu/prove
  else
    python3 tests/prove.py $dir $dir/gpu "${@:3}"
    $3 $dir/program $dir/gpu/deferred% --test-keys --keep $dir/gpu/keep --weights $dir --requests $dir/requests --defer --batches 2 --check "${@:4}"
    cmp $dir/{c,g}pu/weights.proof && cmp $dir/{c,g}pu/batch.proof && cmp $dir/cpu/batch.proof $dir/gpu/deferred0 && echo "$case: the same"
  fi
done
