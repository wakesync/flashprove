-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq
import Proofs.Existence.Tables
import Proofs.Formats.Planned
import Proofs.Goals.LongExactRequests
import Proofs.Long.Verdicts

open scoped Proofs.Conditions

namespace Proofs.Long
open Statements
variable {files : ParsedVerifierDescription} {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {first : Fin (files.last + 1) → Bool}

theorem no_renewals {T X m} (links : KL.Klv.honestLinks T X) (many : m ≤ X.serves T.pair) : AllowsLinks T X 0 m :=
  (Counts.renews_eq ..).2 ⟨links, ⟨Nat.zero_le _, by rw [Nat.zero_mul]; exact Nat.zero_le _⟩, many⟩

theorem allows {kinds} {rooms : KL.Final.Rooms kinds} {plans first} (accepted : rooms.Planned plans first) (w : rooms.Weights) :
    AllowsLinks (rooms.files 0).schedules (plans 0) 0 (2 ^ 13) := by
  obtain ⟨staff, ⟨rfl, -⟩, ⟨-, many⟩, -⟩ := KL.Final.Rooms.nothingIsEmpty plans first accepted (.inr ⟨w⟩) fun _ => []
  rw [KL.Final.Rooms.Staff.serves] at many
  exact no_renewals (accepted.2 0).1 many

/-- In a partial set, the batches of weights on which a first program never refuses. -/
def quietPlans (accepted : files.rooms.Planned contents first) : PartialProverDescription files where
  contents := contents
  isPartial := first
  accepted := accepted
  Fits secrets p texts := files.iop.Admitted p (withoutScores texts) ∧ Existence.Quiet files first secrets p.1
  admitted _ _ _ := And.left
  total _ _ _ total a := ⟨a, fun h => absurd (total.symm.trans h) Bool.false_ne_true⟩

theorem quiet_any {secrets i} (h : Existence.Quiet files first secrets i) (g) : Existence.Quiet files first (secrets.1, g) i := by
  unfold Existence.Quiet at h ⊢; dsimp only; exact h

end Proofs.Long

open Statements Proofs Proofs.Long in
theorem Proved.longBf16WitnessesExist : delta% Statements.Goal.longBf16WitnessesExist := by
  intro files contents first accepted weights
  have := Formats.faithful_of_planned (.inr accepted)
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨⟨secrets, quiet⟩, T, witnesses⟩ := Existence.partial_exist O V weights.symm accepted
  have renews := allows accepted (files.weightsEquiv secrets.1)
  rw [show files.rooms.files 0 = files.contents 0 from rfl] at renews
  refine And.intro renews ?_
  refine ⟨quietPlans accepted, rfl, rfl, ⟨secrets, fun g p _ a => ?_⟩, ?_⟩
  · dsimp only [quietPlans]; exact And.intro a (quiet_any (quiet p.1) g)
  exact ⟨T, witnesses⟩
