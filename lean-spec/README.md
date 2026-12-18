# The statements of FlashProve 2

Read [../readable/spec/STATEMENTS.html](../readable/spec/STATEMENTS.html) first. Its Lean is in Statements/Surface and Theorems/Surface. A client's yes on listed keys rests on that page, since their files are written from its text. The pages here are for keys that are read from files: your own model classes, judges, and listed keys that you keep yourself. They reach a client on listed files by runs alone, and only in decisions (../readable/README.md). They stand on definitions of their own and on the semantics in ../lean, with English beside each, and are proved from lemmas of [../lean](../lean/README.md).

| Page | Content | Theorems | Lean |
|-|-|-|-|
| [STATEMENTS.html](STATEMENTS.html) | the spec language's semantics (../lean/KL/Eval*); binding, soundness, completeness and zero knowledge for all descriptions that pass a validity check; the executable verifier; batches, links and shared commitments; extra features | 111 | Statements/, Theorems/, Proofs/, ../lean/KL |
| [CODE.html](CODE.html) | the code of translator, validity checker, printer and tensor readers, and two comparisons with notions of ../lean | 2 | Statements/Code/, Theorems/Code/ |
| [RUST.html](RUST.html) | the verifier of [../proved](../proved/README.md): its theorems, and three that join it to STATEMENTS.html | 15 | rust/, ../proved/FV |

Security is for a random oracle, with credit for proofs of work, and no running times are stated. With BLAKE2b descriptions, or the generator that writes them, have to be audited for Fiat-Shamir breaks (else their author is trusted); the validity checks don't do this. Completeness and zero knowledge are for specified provers, under the indexer's keys and fresh randomness; commitments made from published randomness, as those of fastest and bf16, hide nothing. Each page lists its limits. RUNS.md, GAPS.md, KL and Library lie in ../lean.

- **State.** All theorems are built. ../lean/RUNS.md lists the runs under this tree's keys, and nothing is claimed for a key without one. [CLAIMS.md](CLAIMS.md) says which theorems stand behind each claim, and lists the steps back from earlier formats.
- The pages say model class for spec. On STATEMENTS.html the parties are indexer (key generator), provider and verifier, and safeguard bits are part of a request. The check of these bits without the messages (prompt and output) stands apart, in its last section.
- That a description passes the validity checks is shown by runs, not by a theorem. `spec-check` (DescriptionCheck.lean, which has its usage) runs the checks of STATEMENTS.html on the files that klv and klq take; clients don't call it. `extra-check` (ExtraCheck.lean) runs further checks of section 8. One check can take hours and several hundred GiB of memory; ../lean/RUNS.md has the costs. The logs aren't included.
- STATEMENTS.html doesn't show the checks, the translator or the executable's call; translator, checks and the executable's entries beyond the first have to be opened for the step to BLAKE2b, and the printer of specs for what a canonical text means. The other pages quote some definitions without what these call, and RUST.html uses about 125 names that it doesn't define, and shows the files of ../proved with other line breaks and imports. It leaves out the five theorems of ../proved/FV/TopMain.lean, on helpers that the binary's outer part calls (two digests, two reads of bytes and a loop). No theorem of the pages uses them.
- In Proofs/, Goals/ repeats the theorems' types, with the entries of the black boxes unfolded, Further/ has proofs of stronger forms, Earlier/ has the earlier forms of ../readable's theorems and definitions that, but for one file, only proofs use, outside the tests on statements (their comments may name dropped theorems), among them an older game for batch provers, «the page» means Statements/, numbers of cards such as 7c are those of ../lean/CARDS.md, and a few elaborators leave a check to Lean's kernel. In comments, a name in backticks stands for the block that defines it, which may have several definitions.

## Build and check

With elan, on Linux, after `lake build` in [../lean](../lean/README.md) and [../proved](../proved/README.md):

    bash ../readable/check.sh kept   # the theorems of these pages; last line "check.sh: part passed .."
    bash ../readable/check.sh        # all, with the kernel's runs
    lake build                       # then spec-check and extra-check

[../readable/README.md](../readable/README.md) has the steps, what they trust, the sums of the sources and the record. The first line takes about 20 minutes on 46 threads, behind Aeneas's library, and the second trusts it as a part; both allow the axioms propext, Classical.choice and Quot.sound alone. The second has never passed from nothing in one call; set THREADS lower, or it overruns memory. The passes of a second kernel, which no program here repeats, cover these theorems too. The check also reads these pages' statements again without their proofs (boxes still load theirs), but a hostile file of proofs can still replace a statement or change what is compiled (../lean/GAPS.md, 7). It doesn't check ../lean or ../proved (most theorems of RUST.html), which have checks of their own, nor that these pages show these files.

AI systems wrote this folder, with edits by one of the authors ([CREDITS.md](CREDITS.md)).
