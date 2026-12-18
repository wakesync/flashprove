#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# sh translate.sh: translates the crate (src/, and ../third_party/*/proved_*.rs) by Charon and Aeneas, for this machine and for the browser, and compares both with FV/Gen, byte for byte.
# It takes charon and aeneas from PATH (README.md), and writes in out/translation. The exit code is 3 if one is missing.
# That they are built from the commits in pins is trusted.
set -eu
unset CDPATH
cd "$(dirname "$0")"
. ./pins
charon version 2> /dev/null | grep -qF $charon && aeneas -version > /dev/null && root=$(rustup run $charon_rust rustc --print sysroot) || {
    echo "MISSING: Aeneas at $aeneas, Charon at $charon, and Rust $charon_rust with rust-src" >&2
    exit 3
}
[ ! -d out/translation ] || rm -r out/translation
mkdir -p out/translation
sh build.sh lay out/translation
cd out/translation
translate() {  # NAME SYSROOT [FLAGS]
    charon rustc --preset=aeneas --sysroot $2 --error-on-warnings --opaque=fv::kind::_ --dest-file $1/fv.llbc -- src/lib.rs --crate-name fv --crate-type lib $(cat flags) -F unsafe-code -A warnings ${3-}
    aeneas $1/fv.llbc -backend lean -dest $1 -subdir FV/Gen -split-files -filter-trait-methods -all-computable -no-progress-bar > $1/log 2>&1 || { cat $1/log; exit 1; }
    (cd $1/FV/Gen; sed 's/^axiom kind\./opaque kind./' FunsExternal_Template.lean > FunsExternal.lean; rm FunsExternal_Template.lean)
    diff -r $1/FV/Gen ../../FV/Gen
}
translate native default
sh ../../build.sh library "$root" "$root/lib/rustlib/src/rust/library/vendor" out/translation/root
translate web root "$(cat web/flags)"
echo "translate.sh: passed: FV/Gen is the translation of the crate"
