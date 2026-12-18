#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# A tree without examples/ and listed results makes the same prover key from canonical texts, unless plan/written.txt lists a program: nameless.sh DIR [FILE ... [options of index]]
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -eo pipefail
cd "$(dirname "$0")/.."
d=$(python3 own.py --scratch "${1:?}"); shift
[ $# != 0 ] || set -- examples/toy.{model,constraints,par} --toy
texts=(); while [ -f "$1" ]; do texts+=($1); shift; done
python3 run/index.py ${texts[@]} $d/a --prover "$@"
mkdir $d/tree; cp -rs $(ls -d $PWD/* | grep -v '/examples$\|/out$') $d/tree
find $d/tree -name '*.py' -type l | while read x; do cp --remove-destination $(readlink $x) $x; done
echo 'PINS = LAID = APART = {}; SETTINGS = ()' > $d/tree/plan/pinned.py
for x in run/plans.sums plan/written.txt; do rm $d/tree/$x; touch $d/tree/$x; done
python3 $d/tree/run/index.py $(ls $d/a/{model,prove,constraints,par} 2> /dev/null) $d/b --prover "$@"
diff -r -x '.*' -x '*.audit' -x '*.fit*' -x samples $d/a/prover $d/b/prover
echo ok
