# The direct verifier

It is the tool of indexers, providers and tests, has no dependencies and no theorem, and checks one proof against one program or verifier program (PROGRAM.thin; spec/MACHINE.md, section 17). It compiles circuits, checks index records, gives provers the circuit's inputs, and checks their proofs before these leave. Clients run check.py, which asks ../proved, and this one only with --toy or --unkept.

    ./build.sh verifier
    verifier/target/release/verifier PROGRAM PROOF [options]

The last line is YES (exit code 0), or NO with the program's line, its tag and the reason (exit code 1). NO VERDICT (exit code 3) says that the call, the caller's files (as a program of a wrong form, src/form.rs), the machine or this program failed. A YES says TOY or UNCERTIFIED if the header does, and the exit code is then 3. Before it come each commitment's name, ID and hash of its head, the index's ID and hash of its record, the numbers at which the layout lets requests begin, bits and scores, the program's hash and the batch's name. A batch's yes counts only beside the yes of a commit proof or link that prints the same line, for both commitments. A verifier program with a label (header "written") is taken only if client/src/road/labelled.txt, compiled in, lists it; proofs then hash the label, not the file. A build on x86-64-v3 or v4 with PCLMULQDQ runs only on such CPUs.

Beside PROGRAM.thin it reads PROGRAM.seal, PROGRAM.thin.late and PROGRAM.bound, if the program needs them. One file may be -, the standard input.

- --head STACK=FILE, --names STACK=FILE: that commitment's commit proof or link (its head is enough), and its names.
- --keep FOLDER: in their place, a prover's FOLDER/STACK.index and FOLDER/public/STACK.names; a site's safeguard lies in FOLDER/guard, and takes --head and --names. A toy without PROGRAM.seal takes FOLDER/index.seal.
- --seal FILE: the index record, from your own verifier key, in place of PROGRAM.seal. A link takes that of its commit program. One of another description, or but for links of another length, gives no verdict.
- --layout FILE: the layout's bytes, if requests share slots.
- --receipts FILE: the requests to check.
- --requests FILE: the client's own lines, one for each receipt; a malformed one gives NO. Only number, score, bits, receipt and opening are then taken from the provider's. "bits" in the client's own line are passed over (check.py refuses such a line).
- --openings FILE: for the provider's own check, the openings of all numbers, whose bits it then prints.
- --committed FILE: requests without texts. These bits count only beside the holder's check of the same proof and number (spec/ENDS.md, section 6).

An index record is checked by the program "index" with --seal, --tapes and an empty PROOF (spec/MACHINE.md, section 13).

For any proof:
- --words FILE: the model's words, for a program that reads any (spec/HIDING.md, section 6).
- --tapes FOLDER: the files that the check of a record, or a commit program without a circuit, weighs, by their digests.
- --factored N: from so many entries on, a public array isn't laid out if the lines that write it can stand in for it (2^12 unless given). It changes no verdict.
- --ahead N: lines run side by side, at most so many past an unfinished one (4,096 unless given; 0 for one at a time).
- --toy: a YES with TOY or UNCERTIFIED exits with 0.
- --trace: prints the transcript after every step of its chain, and phi whenever it changes.
- --time: prints slow lines, and the time by kind of instruction. Both run one line at a time.
- --tape FOLDER: compiles the circuit (MACHINE.md, section 17) into FOLDER, with a bill for tests/tape_bill.py, and gives no verdict (exit code 6). Its outputs are compared with those of the verifier's own run, on PROOF or, without it, on random bytes (--blind SEED fixes them). Only a program without a circuit may skip this. --other FOLDER tests another compiler's circuit: well formed, of bounded degree, and equal at two points of the checker's own choice (inputs with one prime count as one). It prints the hash of its addresses. With --masks FILE (u32 line, k and m, the numbers of m words as u32, and rows of m bytes) each row sets these words for one point: to 0, 1, 1 less the next word (2) or at random (3). A row with a 2 sets the line's first k challenges to 0. Then the two points with random words compare only the terms under the challenges of the tag words/bits.
- --inputs: for a prover. It checks nothing, prints the circuit's inputs as it reads the proof, and exits with 4 at the delegation point.
- --values: for plan/blind.py. It takes any bytes, prints each check's values, and exits with 4 and no verdict.
- --bill: prints each line's CPU time, for tests/verifier_bill.py.

Outputs must be new or empty, unless the variable PROVE_REPLACES is set, and lie where no other account can change them, unless ONE_USER is.

Unsafe Rust serves speed, but for the call that turns core files off, and each place has a line SAFETY with the reason, or calls a function whose own words give it. There are vector instructions, which the build fixes (x86-64-v3 or v4, and pclmulqdq) and the start looks for, an allocator that keeps freed blocks, a proof that grows in place as it is read, and a pool of threads. Lines that run side by side also share buffers without locks. That is sound only if src/flow.rs and src/compile/mod.rs know all buffers that a line reads and writes. This depends on the program and not on the proof, and it is argued and tested, not proved: give it no stranger's key (--unkept) outside a sandbox.

A new instruction that reads the proof belongs in in_turn (src/flow.rs) and ahead_of_handover (src/tape.rs), and the keys that it only reads in names (src/lazy.rs). One on trees needs its step in src/form.rs.
