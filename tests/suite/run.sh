#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The provers against Lean's plans and verifier: tests/suite/run.sh short|long|cards|size [DIR]. README.md says what each part shows.
case $1 in short|long|cards|size) ;; *) echo "tests/suite/run.sh short|long|cards|size [DIR]"; exit 3; esac
export kept=${KEPT:-${XDG_CACHE_HOME:-~/.cache}/proved-inference/lean}
[ -n "$KL" ] || [ ! -e $kept/built/klv ] || KL=$kept/built
for x in KL PK CLIENT SITE; do [ -z "${!x}" ] || export $x=$(realpath "${!x}"); done
export cores=$(env -u OMP_NUM_THREADS nproc)
export PICK="^[0-9]+ part ${PART:-[a-z]+} (${1/long/long|short}) .*($PICK)" JOBS=${JOBS:-$(((cores + 1) / 2))} OMP_NUM_THREADS=${OMP_NUM_THREADS:-4} LEAN_STACK_SIZE_KB=8000000
export room=${GB:-$(cd "$(dirname "$0")/../.."; python3 -c 'from plan.progress import free_memory; print(int(free_memory() / 1e9))')}
[ $1 != short ] || export ABREAST=1 turn='flock out/.scratch'  # Toys and their batches are proved in turn, for memory.
cards=
if [ $1 = cards ] && nvidia-smi -L &> /dev/null; then python3 "$(dirname "$0")/../../start.py" build gpu || exit; cards=$(echo /dev/nvidia* /proc); fi
site=
[ -z "$SITE" -o -z "$cards" ] || site=$(cd "$(dirname "$0")/../.."; python3 -c 'import json, os, own
print(*(x := own.begun(own.Path(os.environ["SITE"]), new=False) / "private").glob("keep"), json.load(open(x / "site.json")).get("mark", ""))') || exit 3
shift

part() {  # NAME LEVEL GB NEEDS...: waits till so much memory is left by the other jobs
    local x gb=$3 mark=out/suite/gb/${top##*/} ahead=$(grep -B1 "^${D##*/} " $top/jobs | cut -d' ' -f1 | head -n -1)
    export CUDA_CACHE_PATH=$D.home/cuda; mkdir -p out/suite/gb
    for x in {1..50}; do [ -z "$ahead" -o -e $mark.$ahead ] || sleep 0.2; done  # First tries go by the list.
    for x in "${@:4}"; do [ -n "${!x}" ] || gb=-$x; done
    [[ $gb = -* || $gb -le $room ]] || gb="-$gb GB of free memory"
    [[ $gb != -* ]] || { touch $mark.${D##*/}; unrun "${gb#-}"; }
    exec 8> out/suite/gb/turn
    while flock 8; do
        local held=()
        for ((x = 0; x < room && ${#held[@]} < gb; x++)); do exec {one}> out/suite/gb/$x; flock -n $one && held+=($one) || exec {one}>&-; done
        touch $mark.${D##*/}
        [ ${#held[@]} -lt $gb ] || break
        for one in ${held[@]}; do exec {one}>&-; done
        flock -u 8; sleep 5
    done
    exec 8>&-
}
toy() { $([ $1 != cpu ] || echo $turn) python3 tests/suite/toys.py "$@"; }
member() { export TINY=1 CELLS=1 "$@"; }  # the settings of a class (../joined.py)
rehearsed() { [[ $1 != record:* && $1 != member:* ]] || toy key ${1#record:}; python3 tests/rehearse.py $KL 2 "$@" $([[ $* =~ --wrong|--stray ]] || echo --whole); }
tied() { local x; x=$(toy key $1); python3 tests/suite/tie $x $D "${@:2}" | says ok; }
replayed() { python3 tests/suite/replay.py $D ${1:?}/kit $(dirname $1/*/proof) "${@:2}" | says ok; }
asked() { python3 tests/suite/klv.py $D/work ${1:?}/{kit,linked.ids,linked} $1/cache/proved-inference/lean "${@:2}" | says ok; }
carded() { toy cards $1 | tee -a /dev/stderr | tail -n 1; }
both() { python3 tests/suite/cases.py "$@"; }
export gpus=tests/suite/gpus.py real='"work": 10, "lanes_work": 18, "draw_work": 21, "query_work": 23, "position_bits": 108, "largest_code": 16384, "byte_price": 2000'
export eight="$real"', "weight_tails": 8192, "second_running": 458752, "weight_running": 245760, "index_running": 458752'
export -f carded both part toy member rehearsed tied replayed asked

table() {
    [ -s $top/results ] || return
    echo; echo "part       ran  passed  failed  skipped"
    for x in plans bytes tie replay verifier; do
        grep -E "^\w+ +[0-9]+ s  part $x " $top/results | awk -v x=$x -v all=$(grep -c "^[0-9]* part $x " $top/jobs) '{ ok += $1 == "ok"; skip += $1 == "skip" }
            END { if (all) printf "%-8s %5d %7d %7d %8d\n", x, all - skip, ok, all - ok - skip, skip; else print x, "has no job at this level" }'
    done
    echo "exit code $1"
}
trap 'table $?' EXIT; trap 'exit 1' INT TERM HUP
. "$(dirname "$0")/../jobs.sh"
# jobs
part plans long 55 KL; member LONG=0 FAR=2 JOIN='{"own": 2}'; rehearsed member:uneven/b
part plans long 50 KL; member LONG=0; rehearsed member:fuller/b
part plans long 102 KL; rehearsed record:far/128
part plans long 50 KL; rehearsed record:long
part plans long 25 KL; member DEALT=1 SET='{"slopes": 1024, "ring": 64}'; rehearsed member:fuller --without '^(near|all bits)'
part tie long 5 KL; tied paired-real; tied fastest-shared-eight-real
part tie long 5 KL; for x in shared-rooms classifier judge stated tight; do tied fastest-$x; done
part tie long 5 KL; for x in alone paired-shared paired-classifier paired-tight; do tied $x; done
part tie long 14 KL; member LONG=0; tied member:fuller
part tie long 5 KL; tied mixed-llama; tied mixed-llama --plants; tied mixed-plain-shared
part replay long 20 KL; replayed $(toy cpu mixed-mamba)
part tie long 12 KL; member LONG=0 FAR=2 JOIN='{"own": 2}'; tied member:fuller
part replay long 45 KL; for x in long far/128 far/128-total; do replayed $(toy cpu $x); done
part replay long 26 KL; for x in fastest-shared-rooms/b fastest-classifier alone paired-shared; do replayed $(toy cpu $x); done
part replay long 45 KL; member; for x in fuller uneven; do replayed $(toy cpu member:$x); done
part plans long 37 KL; member; rehearsed member:broader --without '^(near|all bits)'; rehearsed member:uneven --stray 40 --without '^(near|all bits|true sums|check sums|rows first)'
part plans long 30 KL; member; rehearsed member:short --once thin
part plans long 13 KL; member; rehearsed member:front --once weights --link; rehearsed member:short --once safeguard --taped
part plans long 77 KL; rehearsed record:paired-shared
part plans long 80 KL; rehearsed record:mixed-mamba
part plans long 16 KL; rehearsed record:mixed-llama --once thin
part plans long 35 KL; rehearsed chain:1; rehearsed chain:1 --wrong M:1 --part 1/20
part plans long 30 KL; rehearsed record:fastest-tight
part plans long 23 KL; rehearsed late:1
part plans long 23 KL; rehearsed record:fastest-judge
part plans long 22 KL; rehearsed record:fastest-classifier
part plans long 22 KL; rehearsed record:fastest-shared-rooms/b
part plans long 19 KL; rehearsed record:fastest --once thin; rehearsed record:fastest --once weights --link; rehearsed record:fastest --once safeguard --link
part plans long 14 KL; rehearsed record:alone --once thin; rehearsed record:alone --once thin --wrong tail:1
part plans long 13 KL; rehearsed safeguard:; rehearsed safeguard:packed; rehearsed safeguard:packed --wrong own_signs:0 --part 1/30
part plans long 12 KL; rehearsed toy:1; rehearsed toy:1 slopes=64; rehearsed coded
part plans long 12 KL; rehearsed record:paired --once thin --wrong counts:0
part plans long 11 KL; rehearsed record:fastest-stated --once safeguard --taped
part plans long 11 KL; rehearsed record:fastest-shared --stray 1 --without '^(near|all bits|true sums|check sums|rows first)'
part verifier long 45 KL; for x in long far/128 far/128-total; do D=$D/${x/\//.} asked $(toy cpu $x); done
part verifier long 26 KL; for x in fastest-shared-rooms/b fastest-classifier alone paired-shared; do D=$D/${x/\//.} asked $(toy cpu $x); done
part verifier long 45 KL; member; asked $(toy cpu member:uneven)
part verifier long 20 KL; asked $(toy cpu mixed-mamba)
part plans short 18 KL; rehearsed record:fastest
part replay short 7 KL; replayed $(toy cpu paired)
part tie short 5 KL; tied far; tied far --plants
part replay short 1; replayed examples/stored --same-keys; replayed examples/stored --changed
part verifier short 1; python3 tests/lowered.py $D | says ok
part plans short 3 KL; rehearsed safeguard: --apart twin; rehearsed safeguard: --apart twin --wrong tail:2
part replay short 10 KL; replayed $(toy cpu fastest)
part tie short 13 KL; member; tied member:uneven
part verifier short 8 KL; python3 tests/suite/small.py $D/small | says ok; python3 tests/suite/replay.py $D $D/small/kit tests/suite/small | says ok
part plans short 4 KL; rehearsed late:1 --without '^(near|all bits)'
part plans short 10 KL; rehearsed record:paired --once thin
part plans short 10 KL; rehearsed safeguard: --once safeguard --taped
part plans short 5 KL; rehearsed record:paired --once weights --link
part plans short 3 KL; rehearsed toy:1 --wrong true_slope:3
part tie short 3 KL; tied long
part tie short 3 KL; tied mixed-mamba
part verifier short 6 KL; asked $(toy cpu paired)
part verifier short 6 KL; asked $(toy cpu fastest)
part tie short 2 KL; tied fastest
part tie short 2 KL; tied paired; tied paired --plants
part tie size 26 PK; JOBS=2 python3 tests/suite/tie $PK $D | says ok
part verifier size 50 KL CLIENT; set -- $CLIENT/got/batches/*; JOBS=2 python3 tests/suite/klv.py $D/work $CLIENT/{kit,pins} $1 $kept | says ok
part replay size 8 CLIENT; OMP_NUM_THREADS=$((cores / 2 + 1)) python3 tests/suite/replay.py $D $CLIENT/kit $CLIENT/got/batches/* --keep $CLIENT/keep --every ${EVERY:-1} | says ok
part bytes cards 100 PK; for x in $PK/proof.jsonl $PROGRAMS; do python3 tests/suite/cuts.py cards $x out/suite/cuts/$(sha256sum < $x | cut -c1-8) | says ok; done
part replay cards 60 SITE; python3 tests/suite/cards.py site $SITE $D/row $ROOM; replayed $D/row --every 16
part replay cards 20 KL; replayed $(carded fastest-shared-eight-real)
part verifier cards 12 KL; x=$(both ahead sh -c 'python3 $0 @/s plan' tests/suite/small{.py,/model}); cp -a $x/s $D; tests/suite/small_prove.sh $D/s $gpus --strict --host-heap 1; cp $D/s/small/seals/* $D/s/kit; python3 tests/suite/cards.py small $D/s $D/row; replayed $D/row; for x in "s/small commit twin" row/drawn; do set -- $x; python3 tests/suite/klv.py $D/$1.work $D/s/{kit,small/ids} $D/$1 $D/s/plan batch lines ${@:2} | says ok; done
part bytes cards 45 KL; carded far/128,128-total
part bytes cards 44 KL; member SET='{"slopes": 1024}'; carded member:fuller
part bytes cards 44 KL; member SET='{"slopes": 1024}'; carded member:short
part bytes cards 44 KL; member SET='{"slopes": 1024}'; carded member:broader
part bytes cards 20; both exact tests/exact.py @ cards=8 experts=8 layers=1 slots=1 positions=256 turns=256 width=256 neurons=256 heads=8 everywhere=true rare once 'ends={"lines": 2048, "at_once": 1}' 'model={"heads": 4, "sources": 2, "vocabulary": 300}' "engine={$eight"', "halved": true, "narrow": 3, "copy_along": 64, "sides": 2, "few_roots": true, "weight_cosets": 2}'
part bytes cards 10; both super tests/super.py proof @ cards=8 slots=2 positions=128 whole=1 groups=2 heads=8 width=1024 key_heads=8 running=1 'pattern=M*E' "engine={$eight"', "slopes": 1024}'
part bytes cards 16; both far tests/long/far.py @ cards=8 experts=8 heads=8 layers=1 slots=1 positions=256 length=512 g=128 'labels=[130560, 16896]' offset=49152 width=256 neurons=256 safeguard=null "engine={$eight"', "narrow": 3}'
part bytes cards 20; CELLS=1 FEW=1 both menu tests/menu.py plan uneven '{"layers": 2, "slots": 2, "packed": true, "folder": "@", "engine": {'"$real"', "weight_tails": 8192, "slopes": 1024}}'
part bytes cards 20; FAR=2 FEW=1 DEALT=1 JOIN='{"parts": 2, "own": 4}' both menu tests/menu.py plan llama '{"layers": 2, "positions": 512, "folder": "@", "engine": {"slopes": 1024}}'
part bytes cards 20; FAR=2 FEW=1 DEALT=1 both menu tests/menu.py plan uneven '{"layers": 2, "positions": 256, "folder": "@", "engine": {"slopes": 1024}}'
part bytes cards 16; both ops
part bytes cards 16; both ops --junk
part bytes cards 14; both late_ops
part bytes cards 14; both late_ops --junk
part bytes cards 28 KL; carded long
part bytes cards 20 KL; carded mixed-mamba
part bytes cards 20 KL; carded mixed-llama
part replay cards 22 KL; replayed $(carded paired-real)
part verifier cards 15 KL; asked $(carded paired)
part bytes cards 14 KL; carded fastest-shared-rooms/a,b
part bytes cards 20 KL; carded fastest-classifier-tight
part bytes cards 24 KL; carded alone-shared-tight
part bytes cards 18 KL; carded fastest-judge
part bytes cards 10; both noise tests/tick.py @ --cards 8 --sides 2 --layers 1 --set "{$real"', "weight_tails": 131072, "weight_cosets": 4, "root_points": 5}'
part bytes cards 10; both noise tests/tick.py @ --cards 2 --layers 1 --set "{$real"', "weight_tails": 1048576, "weight_cosets": 2}'
part bytes cards 8; both ops_long
part bytes cards 8; both ops_long --junk
part bytes cards 4; both binary
part bytes cards 4; both binary --size 40 --points 5 --bits 128 --narrow 3
part bytes cards 4; both folded
part bytes cards 4; both folded --size 5000 --log-rate 3
part bytes cards 4; both noise tests/tick.py @ --cards 8 --sides 2 --layers 1 --size chunks
part bytes cards 8; x=$(both ahead bash tests/limbs.sh cpu @); cp -a $x/. $D; tests/limbs.sh gpu $D $gpus --host-heap 1 | grep -c 'the same$' | says 4
part bytes cards 4; export KL=; x=$(both ahead python3 tests/row.py toys @ ten); tests/care.sh $x/ten 0 $D/care $gpus | says passed
