# Comparing provers

With the test keys, the CPU prover and the GPU prover are built to write the same proof, byte for byte (../spec/LIMITS.md says what was compared). A trace shows where they part. One place is known: the call ints_root finds its advice, a Cholesky factor, in doubles, and the two add in another order. In hidden's commit proof on Maverick, under earlier keys, 23 of 96 calls differed, by at most 57 in 2^40, both within the rules of the proof, and none in fastest.

    make -C cpu
    cpu/prove PROGRAM PROOF [--test-keys | --weights-key FILE --master-key FILE --seed FILE] [--keep DIR] [--second DIR] [--index DIR] [--weights DIR]
              [--requests FILE --receipts FILE] [--openings FILE] [--layout FILE] [--words FILE] [--verifier PROGRAM]
              [--check] [--trace FILE] [--dump LINE] [--replay DIR [--model FILE.py]]
    python3 cpu/diff.py CPU_TRACE OTHER_TRACE [CPU_PROOF OTHER_PROOF]

- **--test-keys:** the PRF key "proof" is 32 bytes of 1, the key "weights" 32 bytes of 2 in a first table and of 3 in a copy. They hide nothing, so both provers take them only for toys, and this one also for the setup of an index, which is public.
- **--seed FILE** (- for the standard input) fixes the proof's PRF key, with the requests. The CPU prover marks, draws again and wipes nothing, so it takes this and the key files for toys only.
- **--keep DIR** holds what a setup program saves (STACK.head; the GPU prover adds a tree in its own format) and what "tie" saves (STACK.index, public/STACK.names and .id). **--second DIR** holds the safeguards' stack and its keys (key, master/key), if the program reads both (master/key also gives a batch's signs), and **--index DIR** the index.
- **--check** (CPU only) finds a planner's faults. It runs the "v" lines too, on the prover's own buffers, so phi and cols are set and the first false "check" is named. It also stops at a "binary" with an offset whose input doesn't fit.
- The CPU prover stops at any access outside a buffer. Without --trace its buffers start as junk.
- LINE is an instruction's line in the program file; the header is line 1.
- A buffer's *bytes* are laid out as in MACHINE.md. In a file, the cards of an "each" buffer follow one another.
- mix(x) is the function of third_party/splitmix64/mix.h.

## --trace FILE
Every buffer is zero at birth. After each instruction that the prover runs comes one line for each buffer that it writes, in any order, and one if it changed the transcript:

    LINE OP BUFFER CHECKSUM ...     one checksum a card, or card 0's if shared; 16 hex digits each
    LINE OP = S                     the transcript's 32 bytes in hex

The checksum covers the whole buffer: the sum mod 2^64 of w_i x (mix(i) | 1) over its bytes read as u32 words w_i, the last one padded with zeros.

Written are, among others (written_buffers in main.cpp): z and answers (commit, given); pos (open); r, coef and maskw (sumcheck), and out and told too (lanes); L and every z (gram); out, held and every G (sums); out and constant (transpose); out and every L (bitproduct); maskw, and every out and weights (bitfold); weights (bitopen); the roles in "writes" (call, but none for fetch, unpack and unpark); otherwise out. Trees and matrices have no line, nor do the GPU prover's raw buffers. diff.py compares the lines that both traces have, so a prover may leave some out. The CPU prover adds "LINE OP @ N", the proof's length so far, by which diff.py names the instruction at which two proofs first differ.

A trace makes the GPU prover run one line at a time, so it hides races and reads of unwritten memory. Under **--last-sums FILE** that prover runs as usual, but all buffers start as bytes 0x5a and last to the end. Each then gets one line, "0 last BUFFER CHECKSUM ...".

**--dump LINE** saves each buffer that this instruction writes as PROOF.LINE.BUFFER, with "/" in a name replaced by "_". **--dump last** saves every buffer after its last use, as PROOF.last.BUFFER.

## The call "noise"
{"op":"call", "name":"noise", "args":{seed, width, bound}, "bufs":{"out": B}, "writes":["out"]} fills B from x_i = mix(mix(8 seed + card) + i), with card 0 if B is shared. Entry i is:
- planes, bits (word i): the low 32 bits of x_i. raw: the low 8.
- list: x_i mod bound.
- int: (x_i mod 2^width) - 2^(width-1), for width < 64. Each digit lies in -128..127, and what the top digit can't hold is dropped.
- bf16: (x_i & 0x83ff) | 0x3c00, or with a width over 8 (x_i & 0x8000) | ((x_i >> 16) mod 0x7f80).
- field: (x_2i + 2^64 x_(2i+1)) mod p.

## Other calls
The CPU prover has no model's code. Under **--replay DIR** a call reads each role that it writes from the file DIR/LINE.ROLE.

With **--model FILE.py** those files are made as the proof goes, so a call may read queried places and anything else that the machine computed. The file defines

    def call(name, args, bufs, config): ...

bufs maps each role to a numpy array [cards, n], or [1, n] if shared, which the function reads, and fills in place if it is in "writes". Ints come as int64 (Python integers past 7 digits), elements as Python integers, planes, lists and bits as uint32, raw as uint8. If the file has a set HALVED of pairs (call, role), those elements come as two uint64 each. config is the header's, plus "request_lines": the lines of --requests as dicts. cpu/calls.py serves the proof. The files stay, so the GPU prover can replay them under the test keys.
