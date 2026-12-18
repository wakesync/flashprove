# Uses of NVIDIA's libraries
Every tensor instruction runs inside a loop of CUTLASS 4.5.0, unedited, or of cuBLASLt. No file has an mma, wgmma or wmma instruction, a cooperative product, or machine code. All runs used the copy of CUTLASS 4.5.0 in flashinfer-python's wheel, which wasn't compared with NVIDIA's tag.

## Kernels that call CUTLASS's loop
They use the Sm80 loop (cp.async), with traits, copies and layouts in shared memory that we chose.

| file | what is ours |
|---|---|
| prover/bits.cuh, for gram.cu, grams.cu and bitproduct.cu | The 1-bit instruction is described as one on 32-bit words, so the loop reads tables as they lie. Patches that nobody reads are left for the compiler to drop. |
| prover/grams.cu | An iterator that draws the loop's steps by ticket and passes over padding, and a layout in which both operands share one staged copy. |

## CUTLASS's own kernel
These run GemmUniversal with the Sm90 loop (TMA, specialized warps) on bytes. All epilogues are ours, read the sums from registers, and do a model's or a proof's next step there.

| file | what is ours beyond tile sizes |
|---|---|
| functions/ints/contract.cuh | The loop is built again for operands with several modes, with our choice among CUTLASS's layouts for the first. Tile schedulers: one walks a list, and one keeps CUTLASS's order but visits a tile twice, for two parts of its depth. Epilogues may keep shared memory, and registers from tile to tile. |
| attend.cu in functions/ints, super and gained | Lists of tiles under the causal triangle. Digits are further modes of a tile. Scores are never stored. |
| functions/ints/linear.cuh, for ints, super and gained | Two matrices or two digits in a tile. The epilogue turns its sums through shared memory by stmatrix and ldmatrix, and applies the neurons' curve. |
| functions/ints/update.cu, functions/ends/logits.cu | Digits as modes. The loud group's sums wait for the tile's second visit. |
| functions/super/linear.cuh | All pairs of digits in one tile. |
| functions/super/expert.cuh, for neurons.cu and neurons.cuh | A launch for each expert. All experts have the same widths. |
| functions/super/scan.cu | The scan's states pass from tile to tile in registers, and between the two parts of a request on all cards through memory. In the class far both products run twice, on the lowest byte of x and on its other digits, and all tokens have weights of 22 bits, not 18. |
| prover/inner.cu, strided.cu, limbrows.cu | In the first two the depth has a second mode, for digits or for places that lie apart. |
| functions/shared/product.cu, compiled again as odd_product.cu | Sums are reduced modulo a byte as they are written. |

Schedulers and epilogues derive from classes in CUTLASS's namespaces "detail". scan.cu and limbrows.cu turn on its extended shapes.

## Other libraries
prover/gemm.h calls cuBLASLt on bytes, and on doubles for functions/exact/attend.cu, with the library's first choice of algorithm. prover/matrix.cu uses CUB's scans, sums.cu the wrappers cuda::ptx, and profile.cpp CUPTI.

functions/hybrid has plain kernels, and calls functions/shared/product.cu. writer/ calls the functions' kernels and adds only plain ones. prover/arena.cpp maps memory by the driver's documented calls, and has no kernel. Nor has prover/hollow.cpp, which maps a page at many addresses. run/beside.py has none either: it extends vLLM's worker, and moves its memory to the host and back with vLLM's own allocator.

prover/health.cu has two plain kernels, which fill and compare memory. prover/secrets.cpp lists the runtime's allocations through the linker's --wrap. tests/clog.py adds atomic additions behind barriers, in a test build.

## Inline PTX
All of it is in the PTX manual: additions and products with carries, clmad, lop3, prmt, bfind, dp2a, dp4a, conversions of bf16, loads and stores with cache hints, prefetch, red, cp.async with barriers and cache policies, named barriers, setmaxnreg (sums.cu and lanes.cu, whose warps have different parts), and ldmatrix and stmatrix, which only move data.

## What the manuals don't promise
A failure here stops the prover or spoils a proof. It can't make a false one pass.
- functions/exact/numbers.cuh, passes.cuh and blocks.cu pass a carry from one asm statement to the next.
- Kernels wait for each other across cards (cards.cu), for a bounded time, also while others are loaded at their first use.
- contract.cuh reads the first word of a TMA descriptor to see that it was made.
- grams.cu knows where the loop stages each operand, and gram.cu takes the loop to clear staged tiles past an operand's end.
- sum.cuh mixes atomic additions of 64 bits with a compare-and-swap of 128 on one element. PTX promises that each is whole and in turn, but not the rest of its memory model beside such a race (ISA 8.4, section 8.7.2). A bundle starts ahead of its predecessor's end, yet reads lists by non-coherent loads.
- The long search for nonces and bitopen.cu take atomic writes between cards, as over NVLink, and don't test for them.
- hollow.cpp takes pages of 2 MB, and shows one page at several addresses. These are promised to agree only once the writing launch has ended, and only to later launches. Here launches overlap, also across cards, without an alias fence. We rely on this: all writes to a byte agree, and a buffer is read behind a write at its own address, or is 0. No mask or secret stream reaches such a page.
- functions/hybrid and writer/hybrid.cu index from one member of a struct into the next, let threads race to write one value, and keep cases apart by an empty asm statement (as super/scan.cuh does).
- sums.cu waits up to 17 s for a kernel's own copies (spec/LIMITS.md, "Machines").
- functions/exact/attend.cu takes cuBLASLt's products of doubles to be sums of IEEE doubles, in any order.
- By a reading of the files of hidden, without runs (functions/far and prover/chain weren't read), we also rely on these: TMA descriptors whose strides don't nest (contract.cuh); where static shared memory of ours and the loop's staged tiles come to lie; and memory that is written as one type and read as another.
