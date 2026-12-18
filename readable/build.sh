#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# bash build.sh programs [SET ..] | all | sum [SET ..] | closed [SET ..] | write | kept | base [NAME ..] | set NAME ..
# programs: writes the files of runs (out/written) and builds the programs (.lake/build/bin, here and in ../lean-spec). all: these, the proofs and the kernel's runs.
# By default it takes all sets. sum: the sums of the sources. write, kept, base, set: parts of all (check.sh).
# closed: the plans of the sets with a closing theorem, which alone emit takes. THREADS: Lean processes at once; GB: free memory.
# It needs Mathlib in ../lean/.lake/packages, ../proved/out/aeneas (see the READMEs there; not for programs), python3 and leanc.
# It writes in out/ and in the .lake of this folder, ../lean, ../lean-spec and ../proved.
set -u -o pipefail; export LC_ALL=C; umask 022; unset CDPATH
cd "$(dirname "$(realpath "$0")")" || exit 2
stop() { echo "build.sh: $*" >&2; exit 2; }
odd=$(find . ../{lean,lean-spec,proved} -path ../proved/out -prune -o -path '../lean/.lake/packages/*/*' ! -path '*/packages/*/.lake*' -prune -o \( -type l -o ! -type d -path './Sets/*' ! -path './Sets/*/*' -o -path './Sets/*/Run' -o -path ./Runs/Certs/Run -o -path ./Runs/Certs/Lines.lean -o -path ./Present.lean -o -path './Sets/*/Expands.lean' -o -name lakefile.lean -o -name package-overrides.json -o -path './*/.*' ! -path './out/*' ! -path './.lake/*' \) -print)
[ . -ef ../readable ] || stop "this folder has to be named readable"
[ -z "$odd" ] || stop "a link, or a file that doesn't belong there: $odd"
for v in LEAN_PATH LEAN_SYSROOT LEAN_CC LAKE_ARTIFACT_CACHE; do [ -z "${!v:-}" ] || stop "$v is set and would change the build"; done
digest() { sort | xargs -d '\n' sha256sum | sha256sum | cut -c1-64; }
sum() { find . ../lean/certificates/certificates.xz ../proved/lake{file.toml,-manifest.json} -regextype egrep -regex '\./(out|\.lake|Sets|NOTICE|(README|RUNS|CREDITS)\.md|CREDITS-FILES\.tsv|spec/STATEMENTS\.html)' -prune -o -type f -print | digest; }
needs() { sed 's|^|../|' "Sets/$1/needs"; }
whole() { [[ $1 =~ ^[A-Z][A-Za-z0-9]*$ ]] && needs "$1" | xargs -r -d '\n' ls > /dev/null; }
lanes() { awk -v n="${THREADS:-$(nproc)}" -v g=$1 -v f="${GB:-}" '/^MemAvailable:/ {m = int((f ? f : $2 / 1000000) / g) + 1; print m < n ? m : n}' /proc/meminfo; }
what=${1:-}; shift; names=$*; [[ $what != @(all|write|kept|base|set) ]] || shift $#; sets=${*:-$(ls -A Sets)}
for s in $sets; do whole "$s" || stop "$s is no set, or lacks a file"; done
closed=$(for s in $sets; do [ ! -e "Sets/$s/Closed.lean" ] || echo "$s"; done)
case $what in
  sum) echo "$(sum)  readable"; for s in $sets; do echo "$({ find "Sets/$s" -type f; needs "$s"; } | digest)  $s"; done
    echo "$(bash ../lean/tools/check.sh sum)  ../lean"; for d in ../{lean-spec,proved/FV}; do echo "$(find $d -name .lake -prune -o -regex '.*\(\.lean\|/lake[^/]*\|/lean-toolchain\)' -print | digest)  $d"; done; exit;;
  closed) for s in $closed; do p=$(sed -n 's/^-- plan //p' "Sets/$s/Closed.lean"); q=${p//-/}; [ "${q,,}" = "${s,,}" ] || stop "$s names the plan $p"; echo "$p"; done; exit;;
  programs | all | write | kept | base | set) [ -d ../lean/.lake/packages/mathlib ] && [ $what = programs -o -d ../proved/out/aeneas ] || { sed -n 8p build.sh; exit 2; };;
  *) sed -n 4,9p build.sh; exit 2;;
esac
mkdir -p out/read || exit 2; [ /dev/fd/9 -ef out/lock ] || exec 9> out/lock; flock -n 9 || stop "another call runs here"
ulimit -s unlimited 2> /dev/null; x=0
# Lake doesn't see the files that a module reads: if they have changed, its compiled files go. Runs of the text read none.
reads() { local now; now=$(digest); [ "$(cat "out/read/${1##*/}" 2> /dev/null)" = "$now" ] || { find .lake/build/lib/lean/"$1" -path '*/Sets/*/Run' -prune -o -type f -exec rm {} + 2> /dev/null; echo "$now" > "out/read/${1##*/}"; }; }
for s in $(ls Sets); do { find "Sets/$s" -type f ! -name '*.lean'; needs "$s"; } | reads "Sets/$s"; done
rm -rf out/written; mkdir out/written && python3 -I tools/runs.py $closed && (cd out/written && python3 -I ../../Runs/split.py ../../../lean/{certificates/certificates.xz,KL/Grants.lean} > /dev/null) || exit 1
{ echo "-- Written by build.sh."; echo import Top.Room; for s in $closed; do echo "import Sets.$s.Rooms"; done
  echo "def Readable.present : List (String × List (String × Readable.Room)) := [$(for s in $closed; do echo "(\"$s\", _root_.Sets.$s.rooms)"; done | paste -sd,)]"; } > out/written/Present.lean
find out/written/data -type f | reads Certs/Run; echo Runs/Run/lists.json | reads Run/Lists.olean
touch out/read/{built,taken}; [ $what != write ] || exit 0
# out/read/built names what was built here, and since it was taken from a part.
lake() { command lake "$@" 2>&1 | while IFS= read -r l; do echo "$l"; [[ ! $l =~ "] Built "([A-Za-z0-9_.]+)( |$) ]] || echo "${BASH_REMATCH[1]}" >> out/read/built; done; }
modules() { find "$@" -name .lake -prune -o -name '*.lean' -print | sed -E 's,^(Runs|out/written|\.\./lean-spec(/rust)?)/,,; s/\.lean$//; s|/|.|g; s/^/+/'; }
proofs="Protocol Prover Direct Chain Dyadic Floats Mixed Modular Third Gauge $(echo Runs/*/) out/written/Certs"
case $what in
  all) all=$(modules $proofs Conform Top* Certified Emit Sets out/written/Sets ../lean-spec);;
  kept) all=$(sed 's/^/+/' tools/kept.txt);;
  base) all=$(modules $proofs | grep -vx +Direct.RealizesTwins | grep -E "^\+($(tr ' ' '|' <<< $names))") || exit 2;;
  set) all=$(modules Sets out/written/Sets Runs/Run | grep -v '\.Closed$' | grep -E "^\+(Sets\.)?($(tr ' ' '|' <<< $names))") || exit 2;;
  *) all=;;
esac
cut -c2- <<< "$all" > out/read/targets
[[ $what != @(kept|base) ]] || { LEAN_NUM_THREADS=$(lanes 6) lake build $all; exit; }
# Commands in Sets/Hidden* and Sets/*/Run run compiled code; the kernel doesn't.
LEAN_NUM_THREADS=$(lanes 8) lake build native $([ $what != all ] || { modules $proofs | grep -vx +Direct.RealizesTwins; sed 's/^/+/' tools/kept.txt; }) || x=1
grep '\.o\.export"$' .lake/build/bin/native.rsp | tail -n +2 > out/read/native && python3 -I tools/dry.py < out/read/native > out/read/dry || exit 1
for f in native dry; do leanc -shared -o out/read/$f.so @out/read/$f || exit 1; done; export DRY=1
LEAN_NUM_THREADS=$(lanes 10) lake build $all $([ $what = set ] || sed -n '/^\[\[lean_exe\]\]/{n;s/^name = "\(.*\)"/\1/p}' {.,../lean-spec}/lakefile.toml) || x=1
exit $x
