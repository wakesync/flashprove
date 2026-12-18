-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Small
import Consts.Frames
import Consts.Texts.Under
/- The tests on the numbers of a class's keys. -/
open KL KL.Klv KL.Bridge KL.Ends KL.Spec KL.Says Consts.Small
namespace Consts.Framed
variable [P : Menu.Depth] (D : Llama.Dial) (q : Terms) (slots spans : ℕ)
theorem keys (S : Ends.Model) : ∀ k ∈ (Menu.more D).keys, k ∉ S.onceKeys := fun k m n => by
  have a : k.toList.head? ∈ [some 'e', some 'h'] := by clear m; revert k; unfold Model.onceKeys; split <;> decide
  rcases List.mem_append.1 m with m | m
  · obtain ⟨x, -, e⟩ := List.mem_filterMap.1 m; split at e <;> cases e
    simp [Narrow.limbs, String.toList_append, toString] at a
  · replace m : k ∈ (if _ then [] else ["budget"]) := m; split at m; cases m
    cases List.mem_singleton.1 m; exact absurd a (by decide)
def honest (B : Spec.Batch) : Bool := ((Menu.lined D oneSlot).at B q.toManner).fits (Menu.lineHonest D) Menu.logit
theorem honest_ok {B} (h : honest D q B) : ∀ x ∈ ((Lineup.menu P D).models false).zip ((Lineup.menu P D).honests false), (x.1.at B q.toManner).fits x.2.toHonest x.2.most :=
  have h := of_decide_eq_true h; List.forall_mem_singleton.2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, List.forall_mem_append.2 ⟨h.2.2.2.2, keys D _⟩⟩
/-- Says.Menu.fits, but for fulfilled and ok. -/
def Suits : Prop := let M := (Menu.lined D oneSlot).at (batch (.menu P D) q slots spans) q.toManner; let R := Small.rows (.menu P D) q
  (M.ranked ∧ q.marked ∧ q.question ≠ 0 ∧ ((rule q R).maximumLength + q.added = q.upTo R ∧ q.upTo R ≤ Says.Menu.context) ∧ ¬q.clamps ∧ M.differs = 0) ∧
    (rule M.toTerms (min M.rows (32 * M.toBatch.longest)) = rule q R ∧ M.vocabulary ≤ M.lines ∧ (guards M).names.Nodup) ∧
    (¬P.plus ∧ q.upTo R ≤ P.context) ∧ (P.picks.2 ≤ 24 → P.ints ∨ P.broad → 1024 ≤ P.least)
instance : Decidable (Suits D q slots spans) := by unfold Suits; infer_instance
theorem Suits.suits {D} {T : Papers} {L : Bridge.Setup} (k : Suits D T.terms T.slots T.spans) (e : L.lineup = .menu P D) (f : Menu.fulfilled D) (ok : Menu.ok (Menu.families D)) : Says.Menu.suits T L := by
  obtain ⟨_, U⟩ := L; subst e; exact decide_eq_true ⟨k.1, k.2.1, f, k.2.2, fun _ => ok⟩
end Consts.Framed
