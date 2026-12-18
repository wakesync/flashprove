#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# sh alike.sh: tests that the crate's functions and constants have the same MIR in every build as under Charon's compiler, but for src/kind.rs and what fast/ replaces,
# and that this MIR names nothing from outside but what names.txt lists. It writes the names that bin/ takes from the crate to out/alike/called.
# A compiler folds constants, types and the choice of methods before Charon sees them, so the same text could mean one thing there and another in a build.
# Heads of types and impls have no MIR. check.sh limits their text.
set -eu
unset CDPATH
export LC_ALL=C
cd "$(dirname "$0")"
. ./pins
mir="--emit=mir -Zmir-opt-level=0 -Zmir-include-spans=off -Ztrim-diagnostic-paths=no -Awarnings"
root=$(rustup run $charon_rust rustc --print sysroot) || { echo "MISSING: Rust $charon_rust. bash check.sh fetch gets it." >&2; exit 3; }
[ ! -d out/alike ] || rm -r out/alike
mkdir -p out/alike/charon
sh build.sh lay out/alike/charon
sh build.sh read "$mir" out/alike
cd out/alike
(cd charon; "$root/bin/rustc" src/lib.rs --crate-name fv --crate-type lib $(cat flags) -F unsafe-code $mir -o ../charon.mir)  # as in translate.sh
for f in *.lib; do
    case $f in *-* | web.lib) skip="kind|par|simd|simd_clmul" ;; *) skip=kind ;; esac
    awk -v skip=$skip -f ../../alike.awk charon.mir > due
    awk -v skip=$skip -f ../../alike.awk $f | diff due - > differs || { echo "$f is read otherwise:"; head -n 20 differs; exit 1; }
done
own=$(sed -n 's/^pub mod \(.*\);$/\1/p' charon/src/lib.rs | grep -vxE 'std|core|alloc|[iu][0-9size]+' | paste -sd '|')
awk -v skip=kind -f ../../alike.awk charon.mir | awk -f ../../names.awk | grep -vE "^($own)::" | sort -u > names
grep -v '^#' ../../names.txt | diff - names || { echo "names.txt doesn't list what the crate names"; exit 1; }
! grep -E '(^|[^A-Za-z0-9_:])<[&( ]*(mut )?fv::' *.main || { echo "bin/ calls a trait's method on a type of the crate"; exit 1; }
cat *.main | awk -f ../../names.awk | sed -n '/^fv::/s/::/./gp' | sort -u > called
echo "alike.sh: passed:" *.lib "have the MIR of Charon's compiler;" $(grep -c '' names) names from outside, $(grep -c '' called) taken by bin/
