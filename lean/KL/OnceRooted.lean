-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceRooted.lean: arguments under a root, after a first step whose result names the provers and goes with each twin. The proofs follow KL/WholeBridge, WholeSealed and FinalRootWholeBridge‡. -/
import KL.FinalRootWholeAnew
import KL.OnceCopies
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open CommitAndProve FlashProve FlashProve.Compiler Ride Function
namespace Recast
variable {I : Interface} {M P F X E U A B : Type} (R : X → Recast I M P F) (back : I.Mode → M) (part : F → I.Part → I.Part) (same : ∀ x, (R x).back = back) (note : X → U) (E)
/-- Each result's programs; further first files stay, with a note from the result, and the commitment is named. -/
def rootedBehind : Recast ((I.also E).also X) M (((P × E × U) × Commitment) × X) F where
  Known := Σ x, (R x).Known × Commitment
  start c p := do pure ⟨p.2, ← (R p.2).start c p.1.1, c⟩
  shows p k := ((((R k.1).shows p.1.1 k.2.1, p.1.2, note k.1), k.2.2), k.1)
  mode k := (R k.1).mode k.2.1
  back := back
  back_mode k m := same k.1 ▸ (R k.1).back_mode k.2.1 m
  file k := (R k.1).file k.2.1
  part := part
variable {R back part same note E}
theorem Asks.rootedBehind {a b} (few : ∀ x, (R x).Asks a b) : (rootedBehind R back part same note E).Asks a b := ⟨fun _ _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ ((few _).1 ..), fun _ _ _ => (few _).2 ..⟩
end Recast
end VerifiableInference
