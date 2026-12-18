# The GPU prover

It runs the prover's lines of a program (spec/MACHINE.md) on 1, 2, 4 or 8 H100s, and writes the proof. serve.py and run/ call it, and let a proof out only behind the verifier's yes.

    make -j8 CUTLASS=/path/to/cutlass build/prove
    build/prove PROGRAM PROOF [options]
    build/prove --test-cards [--gpus N] [--room GB]

Without arguments it prints all options.

## For a provider
| option | |
|-|-|
| --weights DIR | The model's tensors. |
| --keep DIR, --second DIR | What setup programs save, with the PRF keys: the opening of the model, and of the safeguards, whose key also gives the matrices' signs. Never copy these folders or put an older state back. |
| --index DIR | The index's head, record and tree. It is public, and has no PRF key. Commit programs take their own, and links read only its head. |
| --mark DIR | On another disk: where PRF keys are marked (spec/MACHINE.md, section 5). |
| --requests, --layout, --words FILE | What a batch reads (spec/ENDS.md, spec/HIDING.md). |
| --receipts, --openings FILE | What it writes for clients; the provider hands each the opening of its own number alone. |
| --check, --thin PATH | Checks the proof before it is written, and names the verifier (verifier/). |
| --batches N or - | Batches from one load: N, or one a line of the input. --late, --sleeps and --defer go with it. |
| --padding skip | Leaves out work on a bounded shape's padding. Time then tells of the model's sizes. Idle kinds of functions/hybrid are left out in part without it too. |
| --gpus N, --shift N | Which GPUs serve. |
| --verbose | Also prints sizes and names, which tell of the model. |
| --swap | Goes on though the machine has swap, which must be encrypted. |

## For speed and memory
These change no byte of a proof: --pin, --packed and --resident for the weights; --room, --order, --park, --rest and their kin for the cards' memory; --pin-first and --patience for slow hosts; --heap and --host-heap for long exact numbers; --round for the sums of functions/hybrid; --long-roots, --binary-runs and --searchers. --memory shows the peak and stops.

## For finding faults
--no-fuse, --solid, --plain-rounds, --one-track and --no-wait switch short cuts off, and --strict treats a toy like a real program. The rest serve only toys, runs without --keep and test builds: --test-keys, --trace, --last-sums, --dump and --replay ([cpu/TRACE.md](../cpu/TRACE.md)), --profile, --redraw, --wipe, --balance, --boxes and --ahead.

## Exit codes
| | |
|-|-|
| 0 | Done. |
| 1 | Any other failure, which the last lines name. |
| 2 | A wrong call. |
| 3 | A syndrome doesn't fit. |
| 4 | The check refuses the proof, so it isn't written. |
| 5 | A proof was dropped, since rows of its batch were refused. |
| 8 | The heap is full: see --heap. |
| 9 | A row is refused. |
| 10 | The machine lacks room. |
| 11 | A copy's randomness or pad is used up (plan/link.py). |
| 12 | A key file is in doubt. |
| 13 | Not all secrets could be wiped. |
| 14 | The two draws of secrets differ (spec/MACHINE.md, section 9). |
| 15 | A signal stopped it. A shell loop goes on behind it. |

## The code
machine.h says what an instruction is. main.cpp and program.cpp load and run a program. Each other file names its instructions at its top, and [ARCHITECTURE.md](../ARCHITECTURE.md) sorts them by the protocol's steps. [CUTLASS.md](CUTLASS.md) lists the uses of that library.
