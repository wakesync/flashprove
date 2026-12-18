# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Part of alike.sh. Prints the paths and operations in rustc's MIR, without their arguments, and a trait's method without the type.
function paths(x) {
    for (; match(x, /[A-Za-z_][A-Za-z_0-9]*(::[A-Za-z_0-9]+)+/); x = substr(x, RSTART + RLENGTH)) print substr(x, RSTART, RLENGTH)
}
/^([{]alloc |alloc[0-9])/ { memory = /[{]$/; if (!/^[^(]*\(size: /) print "memory of another kind"; next }
memory { memory = !/^[}]/; next }
{
    gsub(/"([^"\\]|\\.)*"|'([^'\\]|\\[^']+|\\')'|[-=]>|[{]closure@[^}]*[}]/, "")
    while (match($0, /(::)?<[^<>]*>/)) {
        front = substr($0, 1, RSTART - 1); inner = substr($0, RSTART, RLENGTH); back = substr($0, RSTART + RLENGTH); put = ""
        if (inner ~ /^::<impl /) put = "::impl"
        else if (match(inner, / as [^ ]+>$/)) { put = substr(inner, RSTART + 4, RLENGTH - 5); inner = substr(inner, 1, RSTART) }
        paths(inner); $0 = front put back
    }
    paths($0)
    gsub(/[A-Za-z_][A-Za-z_0-9]*(::[A-Za-z_0-9]+)+/, "")
    for (x = $0; match(x, /PointerCoercion\([A-Za-z]+|[A-Za-z_]+!?\(|\([A-Z][A-Za-z]*\);|&raw( (const|mut) \(fake\))?/); x = substr(x, RSTART + RLENGTH)) print substr(x, RSTART, RLENGTH)
}
