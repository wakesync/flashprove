#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Lays the listed programs that stored/ holds in FOLDER, for check.py and the page, which test their digests: sh unpack.sh FOLDER
set -eu; umask go-w
: "${1:?}"
from=$(dirname "$0")/stored
grep ' plan ' "$from/../programs.sums" | while read -r sum _ _ _ name; do
    [ "$(cd "$1/$name" 2> /dev/null && b2sum plan *.program | cut -c1-64 | grep -cFxe $sum -e "$(cut -c1-64 plan)")" != 4 ] || continue
    if [ -d "$from/$name" ]; then
        mkdir -p "$1/$name"
        cp --remove-destination "$from/$name"/*.program "$from/$name/plan" "$1/$name"
    elif [ -f "$from/lean/$sum" ] && xz --version > /dev/null; then
        mkdir -p "$1/$name"
        { xz -dc "$from/lean/$sum" | sed -n 2,4p; echo $sum plan; } | while read -r part file; do
            xz -dc "$from/lean/$part" > "$1/part.$$"
            mv -fT "$1/part.$$" "$1/$name/$file"
        done
    fi
done
