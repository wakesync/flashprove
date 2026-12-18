# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Part of alike.sh. Prints rustc's MIR without the items of the modules in skip, and without what differs between the two compilers and changes no result:
# numbers of constants' memory, a mark for Miri, the spelling of a look into a Box, and reads of an enum's tag that nothing uses.
function uses(name,    i, n, x) {
    for (i = 1; i <= count; i++) for (x = item[i]; match(x, /_[0-9]+/); x = substr(x, RSTART + RLENGTH)) n += substr(x, RSTART, RLENGTH) == name
    return n
}
function flush(    i, j, n, x, name, out, idle, seen, known) {
    for (i = 1; i <= count; i++) if (item[i] ~ /^    let mut _[0-9]+: isize;$/) {
        name = substr(item[i], 13, length(item[i]) - 20); n = uses(name)
        for (j = 1; j <= count && n == 2; j++) if (index(item[j], "        " name " = discriminant(") == 1) { idle[j]; n = 1 }
        if (n == 1) idle[i]
    }
    for (i = 1; i <= count; i++) if (!(i in idle)) {
        out = ""
        for (x = item[i]; match(x, /(^|[{])alloc[0-9]+[ :]/); x = substr(x, RSTART + RLENGTH)) {
            name = substr(x, RSTART, RLENGTH); gsub(/[^0-9]/, "", name)
            if (!(name in seen)) seen[name] = ++known
            out = out substr(x, 1, RSTART - 1) "{alloc " seen[name] " "
        }
        print out x
    }
    count = 0
}
/^\/\// { next }
/^[^ }]/ && !/^alloc[0-9]/ { flush(); away = $0 ~ "^([a-z]+ )*(" skip ")::" }
away { next }
/^ +[^ ]+ = no_retag copy / { sub(/ = no_retag copy /, " = copy ") }
/^ +_[0-9]+ = copy \(\(_[0-9]+\.0: std::ptr::Unique<[A-Za-z_:]+>\)\.0: std::ptr::NonNull<[A-Za-z_:]+>\) as \*const [A-Za-z_:]+ \(Transmute\);$/ {
    sub(/\(\(/, "("); sub(/\.0: std::ptr::NonNull<[A-Za-z_:]+>\)/, ""); sub(/Transmute/, "BoxDerefTransmute")
}
{ item[++count] = $0 }
END { flush() }
