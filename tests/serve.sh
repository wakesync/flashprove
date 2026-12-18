#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# serve.py on the CPU prover: a proof gets out, and one that was damaged doesn't. tests/mended.py tries more faults.
[ -n "${JOB_FOLDER:-}" ] || exec python3 "$(dirname "$0")/../own.py" --test "$0" "$@"
set -e
cd "$(dirname "$0")/.."
mkdir -p out
dir=$(mktemp -d out/serve.XXXX)
python3 tests/tick.py $dir --cards 1 > /dev/null
tests/commit.py $dir/setup $dir/setup.proof --test-keys --keep $dir
echo 'python3 cpu/batches.py "$@" | { while read word file; do
[ $word = wrote ] && [ $(wc -c < $file) -gt 64 ] && [ "$BAD" ] && python3 tests/flip.py $file
[ $word = wrote ] && [ ${file%$DROP/proof} != $file ] && rm $file && word=dropped code=5; echo $word $file; done; exit $code; }' > $dir/prover
export DROP=none
touch $dir/a $dir/b $dir/c

serve() { python3 serve.py $dir/program "$@" --keep $dir --test-keys --prover "sh $dir/prover" --plain; }
if serve $dir/plain $dir/a; then echo false accept; exit 1; fi
serve $dir/out $dir/a $dir/b --toy --check
if BAD=1 serve $dir/out $dir/c --toy; then echo false accept; exit 1; fi
rm "$dir/HALTED"
(echo $dir/c; sleep 3; echo $dir/a) | serve $dir/later - --toy
echo $dir/b | serve $dir/later - --toy
test "$(cd $dir && echo out/* later/*)" = "out/a out/b later/a later/b later/c"

# A dropped proof costs its batch alone, but without a known batch it halts.
echo '{"number": 1}' > $dir/known
if DROP=start2/2 serve $dir/some $dir/a $dir/b $dir/c --toy --known $dir/known; then exit 1; fi
if DROP=start0/1 serve $dir/none $dir/a $dir/b --toy; then exit 1; fi
test "$(cd $dir && echo some/* */HALTED)" = "some/a some/c none.private/HALTED out.private/HALTED"
rm "$dir/HALTED"
sed -i '1s/"config":{/&"total":true,/; 1s/,}/}/' $dir/program
serve $dir/total $dir/a --toy
test "$(cd $dir && echo */*/total)" = total/a/total
test -z "$(find $dir/out.private -name proof)"
echo passed
