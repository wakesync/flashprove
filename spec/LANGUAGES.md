# The input languages

Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg ([CREDITS.md](../CREDITS.md)).

What is proved is the *spec*: a *model* (MODELS.md), one or many at once, and its *constraints* (CONSTRAINTS.md), which are safeguards and the decoding rule. How it is proved is set by the *protocol parameters* (PARAMETERS.md). Lean's eval defines the function that a spec names, and semantics/ prints it. The spec and its files set logits, members, scores and bits, and section 5 lists what else does. The programs are derived from these public texts, the files that they name and this tree's constants and lists, and each commitment names the digest of its own block. examples/ has the texts of every listed key and their files. The languages follow a proposal of the collaborators thanked in the first line of CREDITS.md, and have its keywords. This page has what they share.

## 1 Tokens and values
A file has at most 262,144 bytes, all of them printable ASCII or line feeds, and at least one block or prove line. With all names written out, also blocks at each place, a value and all layers together have at most 2^18 parts (numbers, words, lists and calls). Spaces, line feeds and comments (from # to the end of the line) only part tokens.

```
name     [A-Za-z][A-Za-z0-9_]*, if it isn't a keyword
keyword  and constraints flag for layer model not or private protocol prove require step variant
nat      0, or [1-9][0-9]*
number   -?nat(\.[0-9]+)?(e-?nat)?
string   "…" on one line, with the escapes \" and \\
digest   0x[0-9a-f]{64}
sign     { } ( ) [ ] = <= | + * , .
```

A file has protocol parameters alone, or else models, the line prove and a block of constraints, in this order, where each may be missing.

An *expression* is built in levels, the tightest first, and each language adds forms to them. Commas part arguments and items, and none comes last.
1. An *atom* is a number, a name, an expression in parentheses, a file, a list or a call. A file is written file(digest) or file(string, digest). A list has any number of expressions in brackets. A call is a name with one or more arguments in parentheses, each an expression with or without "name =" ahead.
2. A *repeat* is an atom, with or without "nat *" ahead.
3. A *sum* is one or more repeats with + between them.

A token is the longest that can be read, and a number or digest can't be followed at once by a letter, digit, _ or dot. A number has at most 40 characters behind its sign, and its exponent at most two digits. Brackets, parentheses and "not" nest at most 32 deep. A language's *words* are file, its constructors, flags and named values. Words of one language or scheme are plain names in the others. Only models name values of their own.

**Files.** The digest is H(the file's bytes; 9), with H of MACHINE.md. The string is a name of letters, digits, _, dots and dashes that begins with neither of the last two. Tools look for the file beside the text, under this name, the digest or files/DIGEST, in --files DIR also by the ending constants, and refuse one with another digest. A file is a literal that is written elsewhere: one array of integers in JSON, nested at most 8 deep, without spaces or line feed, each number an int of up to 40 digits. A spec names at most 56 files, and check (not Lean's reader) has a bare integer fill under 2^22 entries. Only constants (MODELS.md), tokenizer and a judge model (CONSTRAINTS.md) have other forms.

**Arguments** come in any order, each field once. A constructor's flag is set by its name alone, and has no other form. Any other argument without a name must be the first, and sets the field that is marked "first"; range takes both so. If it is the name of a value of the same constructor, the call is a *copy* of that value, with the other arguments set or replaced. (Lean's reader also types the replaced ones where the copy stands, so it refuses a replaced by_layer outside blocks; keys have canonical texts, which have no copies.) The keywords flag and model may name an argument. A constructor without fields is written without parentheses.

**Lists.** For a number n >= 1, n * list has the list's items n times over, and a sum those of its lists in turn: 2 * [7, 8] + [9] is [7, 8, 7, 8, 9]. Among a list's items such a repeat gives its items, unless it is in parentheses: [1, 2 * [0]] is [1, 0, 0], and [1, (2 * [0])] is [1, [0, 0]]. No list has over 256 items.

**Types.** nat; *pos* is a nat of at least 1; both are below 2^40. *int* is a number without dot and exponent, but -0, and *big* one without sign; int(b) and uint(b) are those of b bits. T[axes] is an array of nested lists, where _ is any length. *real* is any number above 0. A *format* is a value int(b), uint(b) or bytes(n), and range is written where it is offered. In the tables, which print statement/catalog.txt, fields stand in their canonical order, and those without a default are required. An optional field is left out, and not written none.

| constructor | fields |
|-|-|
| int | width (first): pos |
| uint | width (first): pos |
| bytes | width (first): pos |
| range | low (first), high (first): int |

## 2 Canonical form and digest
Each *block* has a canonical form: all models together, the line prove, the constraints, or the parameters. It has no names of the source but those of constraints. Named values and copies are put in, repeats by numbers are written out, and fields that equal their default are left out. The head with " {" behind it, each line and "}" end with a line feed, and a line within braces starts with two spaces. A value stands on one line: Name(field = value, flag, …) with all fields named, in the table's order, or [a, b]. Formats, range and by_layer have bare arguments: int(10), range(-1, 1), by_layer([1, 2]). A file is file(digest). A real number is MeE for M x 10^E, where 10 doesn't divide M: 3e4, 2e-1, 125e-2, 1e0. In a string \ and " are escaped.

The canonical form reads as itself. A text is refused if its canonical form (of a spec, all blocks together) is too long, nests too deep or has too long a number for section 1. A block's *digest* is H("spec 3", line feed, canonical form; 9). A spec's digest is H("spec 3 whole", line feed, the canonical forms of model, prove and constraints; 9). The number rises with each change of a catalog, a default, semantics/ or the rules on members in TAKEN.md that moves a meaning. fp digest prints these, and fp key the hashes of a key's files, which lack the tag. Two texts can mean the same and have two digests, such as a list and a file with its numbers.

statement/syntax.py alone knows how texts are written: it reads them into trees without types, and prints the canonical form. A further syntax is one more reader, in Python and in Lean, and moves no digest.

## 3 Specs and sources
A spec goes to keys as it is written: nothing is cut, joined, rounded or added. Keys and commitments have its canonical form.

A *source* is a looser text in the same syntax, with numerics = real and the standard words of MODELS.md, section 2. fp lower reads it, and writes the spec in a chosen scheme with its files (MODELS.md, section 6). Proofs are about the spec that it writes, never the source.

## 4 From texts to keys
**check** reads the texts (tokens, names, types), holds them to their scheme (forms of layers, fixed values, shapes of arrays) and to what is offered, and names the feature that fails. It takes a model alone, constraints or parameters alone (for their form), or a spec with or without parameters, and with them also asks Lean's reader, if that is built (not for toys, with --key, or variants without prove). For an unlisted key planner, audit and Lean's check may still refuse, and then name no feature.

**Derive** turns spec and parameters into programs, and reads nothing else but this tree's constants and three lists, by which listed programs get emit's circuits and labels (COMPILER.md). run/index.py takes any files that together have a spec and parameters. start.py all, run/kit.py and run/long/setup.py pick theirs in examples/, and options such as --length-keys, --classifier and --judge write other texts from these, which are then the spec and parameters. Texts and files are kept in PK/record. Links that are added later show in the verifier key's par, and not there.

**Commit keys.** Let D be the model's digest, d = H("spec 3", line feed, the canonical Commitment; 9), G the number of this tree's generator (functions/versions.py) and L the digest of the layout (MACHINE.md, section 5), which follows from the others, and from planning with Lean's programs, as all but tests do. The descriptions are

    model, commitment d, generator G, states D, laid as L
    constraints, for D, commitment d, generator G, states the served part's digest, laid as L

The model's key names neither prove nor start_token, so variants share a commitment, and these rest on the verifier key (the second also on the constraints' commitment). A root names no D, so under it the model's words rest on the verifier key.

**A verifier key** has the canonical files model, prove (with variants), constraints and par, and of named files the digests alone; these travel beside it. Each key has the file spec: "spec 3", a line feed, the spec and the parameters with this Key alone, without its name, linked and roots. A batch program's first line has this file's H(..; 9) as "states", and the commit keys. A judge's key is that of its model, a block with this Judge alone (with its start_token, revealing just it; the constraints' description states this block's digest), whole slots, and judge_key, with circuit = search in Commitment unless the model is the served one. The facts have the digests of spec and par, to which client/src/road holds files and first lines, and name revealed values, judges and a flag on these. A client pins the key's digest and each commitment, and takes no proof under another. fp spec prints the texts, with the constants put in if it finds them, and fp check --key compares own ones, for a key that is listed or kept. Of programs it reads only first lines and sizes, and not what bits mean.

Digests only say which texts a key names. That its programs prove them rests on deriving the key oneself, for our listed files on readable/, or on Lean's keep (run/lean.py), which reads texts and files itself and checks a key's schedules (with BLAKE2b their author stays trusted: LIMITS.md, "The argument"), not the verifier programs that verifier/ runs (lean/RUNS.md names the listed keys that have one, and lean-spec/CLAIMS.md what it shows). A client's last line says if its key lacks that. No verifier can count proofs, and security is the target of the audit. A key has a whole spec or none, and checks print which. Those without one are planned from a record alone (record.py), and like --unkept, which goes on without Lean, serve tests.

## 5 What else a proof rests on
**It can change logits, members, scores or bits:**
1. The version. Each scheme's tables and rules (codes, curves, noise, costs, ranges, rules on sizes), the catalog's defaults and the grid of scores are named by the number in the tag, which is raised by hand, and by no digest. They stand in Lean, JSON and Python, which only tests tie. klv and proved/ have them by their build.
2. Faults of the generator, under keys that Lean hasn't kept, and under all keys schedules, or readable/'s text and choices, written for BLAKE2b. Clients' last lines name unkept keys, toys, keys without a spec (Lean keeps none but toys), and files that are taken on trust.
3. What is trusted or only tested: Lean's reader of texts and its reading of tensors from a commitment (several matrices can hold one model), BLAKE2b, proved/'s translation, fast build and list of programs, and client/src/road, which also holds facts to texts; for listed files also emit, the lists of labels and what readable/README.md trusts.
4. The pins. No text names a commitment, so the verifier is told them, also a judge model's two. Under a root the model's words rest on the verifier key.
5. What keep's tie to the spec leaves out: a judge model's bit, a flag on it, and several sets of keys on one commitment (guide/what-is-proved.md; lean/RUNS.md says what has run). Without texts the prover picks the bits of unchecked places.

**The spec fixes it, though it may surprise:** each of hidden's texts is a function and class of its own; prove picks one of two functions on a commitment; a model's commitment serves any start_token; in a class taps and the last cap go by the greatest depth; bf16 reads members at the bounds, with zeros.

**It changes which requests have a proof:** a key's length, slots and cards; the members that the GPU prover serves (TAKEN.md, section 4); refusals of long bf16's first program. The service cuts a text that is too long at its longest key. Each piece is a request, so keys decide what a long text's bits speak of. Malformed, too hot or too long requests are replaced by others ahead of proofs, and their bits concern the replaced text.

**It lies outside:** tokenizer (but for public patterns), the exchange of No and 3775, chat form, end tokens, the seed's origin, and the bars and tests on groups behind a client's exit code. Listed specs allow a score that every reply meets.

**Limits of classes** read no parameter, but were set for the listed keys: head_weight and causal_weight match lengths from 1K to 128K, costs count pages on eight cards, which is the only number taken, and texts must write experts in multiples of 32 or 8. Another length wants a text with its line. That each member's function can be committed is shown only for unlinked keys and sets, behind klq or klr; behind keep alone it may admit fewer, but no more, on the terms of guide/what-is-proved.md. Lean's fits is shown right where it says yes (IsMember.of_fitsTight, in bf16 under a premise). Work and hints are hashed, but not tied to programs, proofs only by klr roster with the parameters, and links aren't in a key's file.
