# Uses of NVIDIA's libraries for the chain
This adds to [../CUTLASS.md](../CUTLASS.md), whose first sentences hold here too.

| file | what is ours beyond tile sizes |
|---|---|
| functions/far/squares.cuh, for attend.cu, weigh.cuh, cells.cu, rounds.cu and link.cu | CUTLASS's own kernel with the Sm90 loop, built again for a shuffled order of lines. A tile scheduler that walks strips of squares and may give a tile its own range of steps, descriptions of operands that are kept between launches, and a spare warp that fetches for the epilogue. Epilogues keep state from tile to tile, read a table in shared memory and write no products. Most of these products are on BF16 lines (lines.cuh), not on bytes. |

net.cu uses CUB's radix sort and prover/gemm.h. squares.cuh and weigh.cuh copy by __pipeline_memcpy_async, and no kernel has a bulk copy. Inline PTX beyond that page's list: ex2, mapa, red into a cluster's shared memory and a cluster barrier. g127.h has one x86 instruction for the host.

## What the manuals don't promise
functions/far/lines.cuh lays q and k as BF16 lines with a marker in every 16th slot, so that the card's own cut of a block of 16 rounds each product. Each start tests this on made-up lines and stops if it fails. --pairs plain does without it, but has proved toys only, and is far too slow at full size: even on all multiprocessors its attention alone took 75 to 81 times as long. A wrong cut spoils a proof, and can't make a false one pass.

functions/far/cells.cu takes its curve from ex2.approx, and compares all 256 values with the table first.

