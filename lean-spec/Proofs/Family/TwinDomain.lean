-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Direct.RealizesTwins
import Proofs.Family.MatrixEntries

/-! The pairs of weights and reference weights that a twin serves. -/

noncomputable section
open scoped Classical Proofs.Conditions
set_option maxRecDepth 20000
namespace Proofs
open Statements Proofs.Front Proofs.Core.Honest

def sizes (S : CommitmentFormat) := (S.rows, S.columns, S.tails, S.spareRows)
theorem codeword_iff {S S' : CommitmentFormat} (e : sizes S = sizes S') (few : S.tails + S.columns ≤ 2 ^ 35) (x y) :
    (arrayOf x.1 = arrayOf y.1 → ∀ s ρ, S.encoding.encode s x ρ = S'.encoding.encode s y ρ) ∧ ∀ s ρ ρ', S.encoding.encode s x ρ = S'.encoding.encode s y ρ' → arrayOf x.1 = arrayOf y.1 := by
  have k := fun M M' => Family.same_entries S.encoding (size := ⟨S.rows + S.spareRows, S.tails + S.columns, 0⟩) few (M := M) (M' := M') (string := [])
  obtain ⟨x, _⟩ := x; obtain ⟨y, _⟩ := y; cases S; cases S'; cases e
  refine ⟨fun e _ _ => by cases Setup.arrayOf_injective e; rfl, fun s ρ ρ' e => congrArg arrayOf (funext₂ fun r c => ?_)⟩
  simpa [CommitmentFormat.matrix] using k _ _ e _ (Nat.lt_add_right _ r.2) _ (Nat.add_lt_add_left c.2 _)

namespace ClosedTwin
variable {c : Closed} (t : ClosedTwin c.V)
/-- The root is laid as the weights are, and all entries are compared. -/
def Mirrors : Prop := sizes (c.V.format false) = sizes t.E.parameters.safeguard ∧ ∀ w (m : t.E.iop.Safeguard), t.E.Matches w (arrayOf m.1) ↔ arrayOf w.1 = arrayOf m.1
theorem mem_matching (k : t.Mirrors) (few : let S := c.V.format false; S.tails + S.columns ≤ 2 ^ 35) (y) : y ∈ t.matching ↔ ∃ w ρ ρ' ρ'', ∀ s,
    t.E.iop.weights.encode s y.1 ρ' = c.V.iop.weights.encode s w ρ ∧ t.E.iop.safeguard.encode s y.2 ρ'' = c.V.iop.weights.encode s w ρ := by
  refine exists_congr fun w => ?_
  have a := codeword_iff (S := c.V.format false) (S' := t.E.parameters.weights) rfl few w y.1; have b := codeword_iff k.1 few w y.2
  rw [k.2]
  exact ⟨fun ⟨u, v⟩ => ⟨fun _ => 0, _, _, fun s => ⟨(a.1 (congrArg arrayOf u) s _).symm, (b.1 v s _).symm⟩⟩, fun ⟨_, _, _, e⟩ => ⟨Setup.arrayOf_injective (a.2 _ _ _ (e []).1.symm), b.2 _ _ _ (e []).2.symm⟩⟩
end ClosedTwin
theorem _root_.Readable.Roster.Built.mirrors {S : Readable.Roster} {R files n} (b : S.Built files) (h : S.HasRoot R n) : (b.closedTwin h).Mirrors := by
  have k {V : ParsedVerifierDescription} {t : Readable.Twinned} {K N H A} (p : t.Passes K N H A (V.contents 0).layout) (is) : sizes (V.format false) = sizes (p.closed is .empty).E.parameters.safeguard := by
    show sizes (formatOf (V.contents 0).schedules false fun _ => True) = sizes (formatOf (p.closed is .empty).E.joint.schedules true fun _ => True)
    rw [p.joint, is]; simp only [sizes, formatOf, p.unindexed]; rfl
  have z := (h.beside b).choose_spec; exact ⟨k z.passes z.is.1, z.matches_iff _⟩
end Proofs
