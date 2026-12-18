# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Shared by the lists of tests. Each line after "# jobs" runs by itself, in a folder $D of its own, under a new folder in DIR.
# Jobs can write only there and in out/, and to what suite/run.sh names in $cards and $site. README.md has the words and exit codes.
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 -c 'import start, sys; start.need(start.ROUTES["test"] + sys.argv[1])' " $needs" || exit 3
mkdir -p out "${1:-out}"; top=$(mktemp -d "$(realpath "${1:-out}")/$(basename "$0" .sh).XXXX") || exit
case $top$PWD in *[!A-Za-z0-9_./-]*) echo "The tests need paths without spaces or signs: $PWD, $top"; exit 3; esac
touch out/.scratch $top/.scratch
export PYTHONPATH=.:tests OMP_NUM_THREADS=${OMP_NUM_THREADS:-2} OPENBLAS_NUM_THREADS=1
mkdir -p client/target verifier/target proved/out/sums; echo "building; the logs go to $top"
printf '%s\n' "./build.sh verifier road proved" "flock cpu/Makefile make -s -C cpu -j" | python3 own.py client/target verifier/target cpu proved/out -- xargs -d '\n' -P 2 -n1 sh -c || exit 1

unrun() { echo "not run without $1"; exit 1; }
says() { tee -a /dev/stderr | tail -n 1 | grep -w "$1"; }
refuses() { { "$@" || :; } | tail -n 1 | sed -E 's/^(YES|PASSED)/false accept: &/' | grep "^NO\|^false" | tee -a /dev/stderr | grep ^NO: > /dev/null; }
judged() {  # PROGRAM PROOF KEEP: yes to the proof, and no once a bit of it is changed
    verifier/target/release/verifier --toy $1 $2 --keep $3 | says ^YES
    python3 tests/flip.py $2
    refuses verifier/target/release/verifier --toy $1 $2 --keep $3
}
tick() {
    python3 tests/tick.py $D/tick "$@"
    tests/commit.py $D/tick/setup $D/setup.proof --test-keys --keep $D
    cpu/prove $D/tick/program $D/tick.proof --test-keys --keep $D
    judged $D/tick/program $D/tick.proof $D
}
second() {  # the second stack's one-time proof and the check of the index record, for the setup in $D
    python3 -c "from functions.ends.once import plan; plan('$D/tick/setup').write('$D/second')"
    cpu/prove $D/second $D/second.proof --test-keys --keep $D
    judged $D/second $D/second.proof $D
    python3 -m plan.indexer $D/tick/setup $D/index | grep passed
    verifier/target/release/verifier --toy $D/index /dev/null --keep $D | says ^YES
    cp $D/index.seal $D/other.seal; python3 tests/flip.py $D/other.seal
    refuses verifier/target/release/verifier --toy $D/index /dev/null --seal $D/other.seal
}
stored() {  # check.py on the stored example, and on a copy with a changed bit
    local x=examples/stored
    python3 check.py $x/kit $x/ids $x/given --requests $x/requests --toy | says ^PASSED
    python3 -m functions.ends.revealed $x/given/receipts > $D/committed
    { python3 check.py $x/kit $x/ids $x/given --committed $D/committed --toy || :; } | grep '^NOT PASSED.*not all numbers'
    cp -r "$x/given" "$D/given"; python3 tests/flip.py $D/given/proof
    refuses python3 check.py $x/kit $x/ids $D/given --requests $x/requests --toy
}
paged() {  # all models of tests/pages.py have one class
    python3 tests/pages.py "$@" > $D/said; cat $D/said
    grep -a '^class [0-9a-f]*$' $D/said >> $D/class; grep -a ^YES $D/said
}
leaned() {  # a toy's site, and all checks of a client with Lean's programs in KL
    test -n "$KL" || unrun KL
    python3 run/toy.py make $D/t "$@"
    python3 run/setup.py $D/t/maverick $D/t/plan $D/site --guard $D/t/guard --mark $D/mark
    XDG_CACHE_HOME=$D python3 run/lean.py keep $D/t/plan --seals $D/site/public/keep
    XDG_CACHE_HOME=$D/cache python3 run/tests/check.py $D/site $D/out $D/proved-inference/lean
    python3 run/tests/offered.py $D/t/plan $D/site $D/out/home $D/out/honest/* $D/offered
}
paired() {  # a site in bf16, in the frame that long requests share
    echo '{"fixes": {"rotary": [{"base": 500000}]}, "long": true}' > $D/record
    python3 run/all.py toy $D/f --version bf16 --record $D/record "$@" > $D/said || test $? = 2
    grep -q 'bf16 paired' $D/f/toy/plan/0/setup.jsonl; grep '^line 1: yes' $D/said
}
alone() { OMP_NUM_THREADS=$(nproc) "$@"; }  # No other job runs beside it, for memory.
job() {
    export D=$top/${1%% *}; export JOB_FOLDER=$D XDG_CACHE_HOME=$D.home/cache XDG_STATE_HOME=$D.home/state; mkdir $D $D.home; touch $D.log
    exec 9>> $top/jobs; [[ ${1#* } = alone\ * ]] && flock 9 || flock -s 9; SECONDS=0
    local word=ok more lacks
    # A verifier that broke off has refused nothing, and a toy's audit must pass.
    if ! python3 own.py $D $D.home $D.log out $cards $([[ $1 != *\$SITE* ]] || echo $site) $([[ $1 != *listed.sh* ]] || echo $sums) -- bash -eo pipefail -c "${1#* }" >> $D.log 2>&1 || { [[ $1 != *unable.py* ]] && grep -aqE "(^|[^s] )NO VERDICT: (line [0-9]|at the end)|^AUDIT FAILS: \w+Error" $D.log; }; then
        word=FAIL more="  ($D.log)"
        lacks=$(grep -aoE "No module named '(z3|ortools|tokenizers|transformers|safetensors|jinja2)|(node|lean): command not found|^not run without .*" $D.log | head -n 1)
        [ -n "$lacks" ] && word=skip more="  ($lacks)"
        grep -aqE "SIGKILL|Killed|exit -9" $D.log && more="$more, killed, most likely for memory"
        grep -aqE "^(AssertionError: \W*)?false accept" $D.log && word=FALSE
    fi
    printf '%-5s %4d s  %.110s%s\n' $word $SECONDS "${1#* }" "$more" | tee -a $top/results
}
[[ $0 = *suite/run.sh ]] || cards= site=; export top cards site sums=proved/out/sums; export -f unrun says refuses judged tick second stored paged leaned paired alone job
sed -n '/^# jobs/,$p' $0 | grep -v '^#' | nl -w1 -s' ' | grep -E -- "$PICK" > $top/jobs || { echo "PICK fits no job"; exit 1; }
python3 own.py $top out $sums $cards $site -- xargs -a $top/jobs -d '\n' -P ${JOBS:-6} -n1 bash -c 'job "$0"'

count() { grep -c "^$1 " $top/results; }
all=$(wc -l < $top/jobs) ok=$(count ok) skipped=$(count skip) false=$(count FALSE)
echo "$ok of $all jobs passed, $skipped were skipped, $((all - ok - skipped)) failed, in $SECONDS s"
[ $false -gt 0 ] && { echo "FALSE ACCEPT: a verifier said yes to what it must refuse"; exit 4; }
[ $((ok + skipped)) -lt $all ] && { echo FAILED; exit 1; }
[ $skipped -gt 0 ] && { echo "passed, but for what was skipped"; exit 3; }
echo passed
exit 0
