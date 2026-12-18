-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.VerifierDescription
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The one-time scripts of a secret.** The _one-time scripts_ of a secret are those that the verifier description lists for the attempts at its commit proof and its link (`formatOf`). -/
def oneTimeScripts (H : KL.Klv.Half) : List (List KL.Move) :=
  (H.ties.1 :: H.ties.2.toList ++
    H.links.elim [] fun l => l.1 :: l.2.toList).map (·.moves)

/-! **The kinds of matrices that scripts draw.** Take the numbers $k$ of the matrices that scripts draw (`scheduleOf`), in order and without repeats. The _kinds that the scripts draw_ are these numbers, each with the kinds listed under $k$ and $k \bmod 2^{24}$, if any. They determine the matrices (`matricesOf`). Matrices drawn from the random string aren't counted. -/
def drawnKinds (kinds : List (ℕ × KL.Run.MatKind))
    (scripts : List (List KL.Move)) :
    List (ℕ × Option KL.Run.MatKind × Option KL.Run.MatKind) :=
  let numbers := scripts.flatMap (·.flatMap fun
    | .draw _ _ arrays _ => arrays.filterMap fun
      | (_, _, .matrix k ..) => some k
      | _ => none
    | _ => [])
  numbers.eraseDups.map fun k =>
    (k, kinds.lookup k, kinds.lookup (k % 2 ^ 24))

end Statements
