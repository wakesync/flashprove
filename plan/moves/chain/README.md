# The chain's schedule

The moves of spec/LONG.md. replay.py, late.py and honest_once.py load these parts after their own. They make no variable or leaf when they are imported, since a schedule's bytes follow the numbers of variables.

| Files | What they follow |
|-|-|
| pairs, carry, links | the claim on pairs, the carry of their sums up to U, and the links from e to the tables |
| run, nets, switch, foldcode | the run, nets and the power constraint, folded trees and the switch |
| third, third_equation | claims in G and in the ring of its logarithms, and G's running claim |
| far_clients | clients of requests that take several slots |
| honest_* | the prover's plans |

Nets with lines have no schedule.
