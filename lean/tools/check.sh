#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# bash tools/check.sh [THREADS [REPLAYS]]: checks this Lean folder, from its text to a replay in Lean's kernel. bash tools/check.sh sum prints the sources' sum.
# THREADS: Lean processes at once in the build; REPLAYS: in the later steps (both by default one per core and per 4 GB free). It needs Linux and 16 GB of free memory or swap. Run "lake exe cache get" first, or Mathlib is built from source. It writes only in .lake (elan may fetch Lean).
# Last line "check.sh: passed: .." and exit code 0; "check.sh: FAILED: STEP: .." and 1; 2 if it can't start. Logs: .lake/check/.
# Trusted: this script, tools/published.sums and README.md, which are in no sum (compare the sum with one from elsewhere); Lean; the compiled files of Mathlib and its packages, which aren't replayed;
# an earlier .lake/build (the last line says so). Nothing here says that the statements say what they should.
set -u -o pipefail; export LC_ALL=C; umask 022
heavy="KL.SpecPlaced KL.Bf16FitStore KL.MemberIntsBounds" need=16   # they need 12, 10 and 8 GB: under 96 GB free they are built and replayed first, one at a time
running="AllowWideSkeleton DistFast DslCatalog EvalFiles EvalPass HybridRooms Mark Parse SpecMask"   # files of KL with code that runs in the build: read them
swapped=""   # definitions that are compiled to other code without a proof: none
cd "$(dirname "$(realpath "$0")")/.." || exit 2
files() { find . -path ./.lake -prune -o "$@" -print | sort; }
sum() { files -type f \( -name '*.lean' -o -name lakefile.toml -o -name lean-toolchain -o -name lake-manifest.json \) | tr '\n' '\0' | xargs -0 sha256sum | sha256sum | cut -c1-64; }
[ "${1:-}" != sum ] || { sum; exit; }
free=$(awk '/^(MemAvailable|SwapFree):/ {s += $2} END {print int(s / 1000000)}' /proc/meminfo) cores=$(nproc)
[ "${free:-0}" -ge $need ] || { echo "check.sh: this needs $need GB of free memory or swap, and ${free:-0} GB are free"; exit 2; }
n=$((cores < free / 4 ? cores : free / 4)); r=${2:-$n} n=${1:-$n}; [[ $n =~ ^[1-9][0-9]{0,3}$ && $r =~ ^[1-9][0-9]{0,3}$ && $# -le 2 ]] || { sed -n '4,8p' tools/check.sh; exit 2; }
for v in LEAN_PATH LEAN_SYSROOT LEAN_CC LAKE_ARTIFACT_CACHE; do [ -z "${!v:-}" ] || { echo "check.sh: $v is set and would change the build: unset it"; exit 2; }; done
odd=$(files -type l; find .lake -type l \( ! -path '.lake/packages/*/*' -o -path '.lake/packages/*/.lake*' \) -o -type f -path '.lake/packages/*/.git' 2> /dev/null)
[ -z "$odd" ] || { echo "check.sh: $(head -n 1 <<< "$odd") leads out of this folder, and Lake could write through it: put a copy there"; exit 2; }
how="built from nothing"; [ ! -e .lake/build ] || how="on an earlier build in .lake/build, which it trusts"
C=.lake/check L=.lake/build/lib/lean; mkdir -p .lake && rm -rf .lake/check && mkdir $C || exit 2
bad() { echo "check.sh: FAILED: $*"; exit 1; }
say() { echo "$((SECONDS / 60)) min  $*"; }
why() { echo "$(grep -aE -m 2 "$1" "$2" | cut -c1-200 | paste -sd' ') ($2)"; }

# text
v=$(lean --version) && [[ $v = *"version $(sed 's/.*:v//' lean-toolchain),"* ]] || bad "text: lean doesn't start, or isn't the version in lean-toolchain (install elan)"
[ ! -e lakefile.lean ] && [ ! -e .lake/package-overrides.json ] || bad "text: lakefile.lean or .lake/package-overrides.json is there, and Lake would follow it first"
told=$(sum); grep -qF "sum of the sources is \`$told\`" README.md || bad "text: the sum of the sources is $told, which README.md doesn't tell"
while read -r s f lines; do   # the sums of FlashProve 0.16.0's files, with these lines of comments cut to their marks /-- and -/ (whole sums: CREDITS.md)
  [ "$(sed 's/^import AsPublished/import VerifiableInference/; s/FlashProve0160/VerifiableInference/g' Library/AsPublished/${f##*/} | sed -E "$(for i in $lines; do echo "$i"'s#^( */-- )?[^/]*( -/)?$#\1\2#'; done)" | sha256sum)" = "$s  -" ] || bad "text: Library/AsPublished/${f##*/} isn't FlashProve 0.16.0's $f under another namespace"
done < tools/published.sums || bad "text: tools/published.sums is missing"
odd=$(files -name '*.lean' | grep -vx ./tools/Axioms.lean | xargs grep -lE 'run_(cmd|elab|meta|tac)|#eval|#guard|_elab\>|\<elab(_rules)?\>|initialize|simproc|(@|attribute *)\[[^]]*\<(tactic|init|delab|norm_num|positivity)\>' | sed 's|^\./KL/||; s/\.lean$//' | paste -sd' '); [ "$odd" = "$running" ] || bad "text: files with code that runs in the build: $odd"
files -name '*.lean' | grep -vx ./tools/Axioms.lean | sed 's|^\./||; s|^Library/||; s/\.lean$//; s|/|.|g' | sort > $C/modules
! grep -vE '^[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*$' $C/modules && ! grep -E '^(Init|Std|Lean|Lake)(\.|$)' $C/modules || bad "text: a file's name is odd, or is Lean's own (above)"
heavy=$(grep -xF "${heavy// /$'\n'}" $C/modules) alone=; [ $free -ge 96 ] || alone=$heavy
m=$(grep -c '' $C/modules); say "text: $m Lean files, sum $told, $v; $cores cores, $free GB free"

# build
ulimit -s unlimited 2> /dev/null || say "the stack limit stays at $(ulimit -s) kB"
(for a in $alone ""; do LEAN_NUM_THREADS=$n lake build $a || exit 1; done) > $C/build.log 2>&1 || bad "build: $(why '^(✖|error)' $C/build.log)"
! grep -aqE 'declaration uses .sorry|PANIC' $C/build.log || bad "build: $(why 'declaration uses .sorry|PANIC' $C/build.log)"
odd=$(find $L ! -type d \( ! -type f -o -name '*.olean.*' ! -name '*.olean.hash' -o -name '*.ir' \)) && [ -z "$odd" ] || bad "build: a link or a further part among the compiled files: $(head -n 1 <<< "$odd")"
(cd $L && find . -name '*.olean') | sed 's|^\./||; s/\.olean$//; s|/|.|g' | sort | comm -3 - $C/modules > $C/odd; [ ! -s $C/odd ] || bad "build: the compiled files aren't the Lean files: $(why . $C/odd)"
[ "$how" != "built from nothing" ] || { grep -aoE '\] Built [A-Za-z0-9_.]+( |$)' $C/build.log | cut -d' ' -f3 | sort -u | comm -13 - $C/modules > $C/odd; [ ! -s $C/odd ]; } || bad "build: taken from a cache, not built: $(why . $C/odd)"
say "build: $m files"
S=$(lean --print-prefix) && P=$(lake env printenv LEAN_PATH) || bad "build: Lean's folders can't be named"
export LEAN_SYSROOT=$S LEAN_PATH=$P LEAN_NUM_THREADS=2 LEAN_STACK_SIZE_KB=1000000; : > $C/mark

# axioms: from each module that no other imports
roots=$(files -name '*.lean' | xargs sed -n 's/^import \([A-Za-z0-9_.]*\).*/\1/p' | sort -u | comm -13 - $C/modules)
xargs -P $r -n 1 sh -c '"$0" --run tools/Axioms.lean .lake/check/modules "$1" > ".lake/check/axioms.$1" 2>&1' "$S/bin/lean" <<< $roots; x=$?
for a in $roots; do say "$(tail -n 1 $C/axioms.$a | cut -c1-300)"; done; [ $x = 0 ] || bad "axioms: one of these walks failed ($C/axioms.*)"
of() { sed -nE "s/^($1) //p" $C/axioms.* | sort -u; }
of module | cmp -s - $C/modules || bad "axioms: not every module was loaded"
odd=$({ of swapped; of unsafe | grep -v '\._unsafe_rec$'; files -name '*.lean' | xargs grep -l _unsafe_rec; } | paste -sd' '); [ "$odd" = "$swapped" ] || bad "axioms: compiled to other code without a proof, or unsafe: $odd"
sed -n 's/^#print axioms //p' Check.lean KL/FinalOlder.lean | sort -u | comm -23 - <(of theorem) > $C/odd; [ ! -s $C/odd ] || bad "axioms: not a theorem: $(why . $C/odd)"
{ of 'theorem|name|opaque|swapped|module' | awk '{do print; while (sub(/\.[^.]*$/, ""))}'; echo Classical.choice; echo Quot.sound; } | sort -u > $C/names
odd=$(for a in $(grep -ohE '(^|[^A-Za-z0-9_./])[A-Z][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)+' --exclude=CREDITS.md *.md | sed 's/^[^A-Z]//' | grep -vE '\.(lean|md|html|txt|tsv)$' | sort -u); do grep -qxF -e "$a" -e "KL.$a" $C/names || echo $a; done)
[ -z "$odd" ] || bad "axioms: the pages name what isn't in the library:" $odd
say "axioms: $(of theorem | wc -l) theorems, among them the $(cat Check.lean KL/FinalOlder.lean | grep -c '^#print axioms ') of Check.lean and KL/FinalOlder.lean; $(of opaque | wc -l) opaque or partial definitions"

# replay
replay() { xargs -r -P "$1" -n 1 sh -c '"$0" "$1" && echo "replayed $1" || { [ $? = 137 ] && echo "killed $1"; }' "$S/bin/leanchecker"; }
{ replay 1 <<< $alone && { echo "$heavy"; grep -vxF "$heavy" $C/modules; } | grep -vxF "$alone" | replay $r; } > $C/replay.log 2>&1 || bad "replay: $(grep -av -m 2 '^replayed ' $C/replay.log | cut -c1-200 | paste -sd' ') ($C/replay.log)"
if grep -q '^killed ' $C/replay.log; then   # out of memory beside others: once more, alone
  mv $C/replay.log $C/replay.first; { grep -avE '^killed |Killed' $C/replay.first; sed -n 's/^killed //p' $C/replay.first | replay 1; } > $C/replay.log 2>&1 || bad "replay: $(grep -av -m 2 '^replayed ' $C/replay.log | cut -c1-200 | paste -sd' ') ($C/replay.log)"
fi
sort $C/replay.log | cmp -s - <(sed 's/^/replayed /' $C/modules) || bad "replay: $C/replay.log isn't one line for each file"
say "replay: $m files"
odd=$(find .lake "$S/lib/lean" -name '*.olean*' -cnewer $C/mark) && [ -z "$odd" ] || bad "build: written after the build: $(head -n 1 <<< "$odd")"
[ "$(sum)" = "$told" ] || bad "text: the sources changed during the run"
(cd .lake/build/bin && sha256sum $(sed -n '/^\[\[lean_exe\]\]/{n;s/^name = "\(.*\)"/\1/p}' ../../../lakefile.toml)) || bad "build: a program is missing"
echo "$(cd .lake/build/ir && files -name '*.c' | xargs sha256sum | sha256sum | cut -c1-64)  the C files that Lean wrote"
echo "check.sh: passed: text, build, axioms, replay of $m files, $how, on $v; sum $told; $((SECONDS / 60)) min"
