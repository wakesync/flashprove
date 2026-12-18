-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- **Read this page first.** The honest prover is the text of Protocol/ on plain values, with a step at each hint (also unseen,
valued). All these steps but one stand in this folder. The prover is a function, not a program: nothing here compares
it with prover keys or the GPU prover, and for a class it runs the class's text, not a member's.

## Order
  Mind, Offer, Signs          registers, and the picks and signs that the witness gives
  pages named as in Protocol  the steps; Class*, Pages, Rerun, Words for classes; Floats*, LateMasks, Modular/ for bf16;
                              Mixed* for classes in bf16; Chain*, Ends, Folded, Pieces, Switch, Third/ for long requests in bf16
  Texts, Said                 the text of each prover, and the messages that it gives
  Promise, Readers            the witness, and the readers' masks
  Plan, Attempts              the same as the compiler runs it (../lean-spec/Statements/Honest.lean)

## What lies elsewhere and has to be read too
  Direct/Twins/Rerun          the step at the hint "line", which a class takes without a circuit
  Direct/Hidden               tape, registers, long masks (Hid.Fair), rows of oracles with their random coefficients
  Direct/Tree, World, Twin    steps on plain values, and the command twin; copies in Dyadic/, Modular/, Third/
  rules marked den            twin builds f.V from these. A rule for a hint would hold for any step, so that f.V has the steps
                              of these pages is seen by printing f.V. Floats/BatchTwins and Mixed/Stages write theirs by hand.
  Direct/BatchDoor*           what a batch's witness meets (Job.Neatly, vow, mine); batchWitness is in Direct/HonestVows
  what claims mean            sums and conditions that the steps use, some given by their property alone. Mainly in
                              Direct/: Slab, Tensor*, Stage*, Sets*, Binary*, Fingerprint*, Index*, Wires, Quer*, Format, Output,
                              Batch*, Region*, Tiles*, Paging, Spot. Floats/: Sum, Carried, Resting. Dyadic/: Site, Planned.
                              Mixed/: Lodged, Guests, Homes. Chain/: Pairs, Scores, Rounds, Implied, Sieve, Paired, Pieces.
  the tie to the theorems     SaysText, Program.Spoken.Named, Voiced.Of, Key.Speaks, Twinned.Speaks (Direct/Honest*),
                              Roster.Built.spoken (Direct/Realizes)
The tie names the messages at right data and a right witness. It leaves open all others (Direct/HonestTotal sends noise). -/
