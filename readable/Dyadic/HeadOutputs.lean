-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The outputs say the rules on own arrays: with all bits, with some, and with a classifier. -/
import Dyadic.Head
import Dyadic.HeadTold
noncomputable section
namespace Readable.Direct.Dy
set_option linter.unusedSectionVars false
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.fix.V Tensor.sized.V Tensor.scaled.V Tensor.V.val Grid.V.run
open KL KL.Spec Readable.Model Model Finset Function
variable [Setting] [Booked] [M : Bfloat] (E : Ends.Model) [X : Fit E] [Y : Mannered]
/-- All that the schedule declares. -/
def AllStated (U : Bf16.Whole) (x : Both) : Prop := let E := U.ends; (coreRules U).Hold x.W ∧ (Behind.verdict E (Says.flagOf E) (excessOf E)).Hold x.W ∧ TextsCopied E x ∧
  ∀ j < E.turns, clientSlots ≤ E.first j → x.Zero (E.picked j E.closing * leadEx E j)
/-- One output for each turn that has clients. -/
def Scores (rows : Axes) (scored : List Output.V) (x : Both) : Prop :=
  List.Forall₂ (Scored E · rows · x) ((List.range E.turns).filter (E.first · < clientSlots)) scored
def ClientsHeard (x : Both) : Prop := ∀ j < E.turns, ¬clientSlots ≤ E.first j → ∀ z ∈ telling E j, x.Zero z
def saidEx : Spec.Ix → Spec.Ex := Says.gated E (Says.spelt (shown.map (Says.flagAt E)))
variable {E} {x : Both} {b : Branch} {scored : List Output.V}
section
omit X
variable {U : Bf16.Whole} [X : Fit U.ends]
theorem unheard_iff (s : U.ends.slots = M.slots ∧ 0 < M.slots) : Unheard U x ↔ AllStated U x ∧ ClientsHeard U.ends x := by
  have p := X.prompted
  unfold Unheard AllStated ClientsHeard TextsCopied excessOf Says.flagOf clientSlots
  simp only [Outline.terms, Outline.slots, ← p, ← s.1]
  cases U.ends.prompted with
  | none =>
    have lt (j) (h : j < U.ends.turns) : ¬U.ends.slots ≤ U.ends.first j :=
      not_le.2 ((Ends.Model.first_lt (s.1 ▸ s.2) X.head.2.2 h).trans_le (Ends.Model.first_le h))
    simp +contextual [lt, and_assoc]
  | some n => simp only [ite_prop_iff_and, forall₂_and, Option.isSome_some, if_true, Option.elim, Option.mem_def, Option.some.injEq, forall_eq', and_assoc]
theorem plain_iff (s : U.ends.slots = M.slots ∧ 0 < M.slots) (p : M.terms.prompted = none) : U.rules.Hold x.W ↔ AllStated U x ∧ ClientsHeard U.ends x ∧ U.ends.unveilRule.Hold x.W := by
  rw [← and_assoc, ← unheard_iff s, rules_parts, Unheard, X.prompted, p]; tauto
/-- **Bits that aren't shown, and a classifier.** -/
theorem told_parts (z : U.ends.slots = M.slots ∧ 0 < M.slots) (c : Classed U.ends) (d : U.ends.differs = 0) (h : b.rules = U.rules) {K : Says.Telling} {place} {names : List String}
    (k : K.items = names.map .inl) (s : names.map place = shown) : (K.on U.ends place (Behind.laid U.ends.prompted U.ends (floating U.ends) b)).rules.Hold x.W ↔
      AllStated U x ∧ ClientsHeard U.ends x ∧ x.Zero (Says.unveilBy U.ends (saidEx U.ends)) := by
  rw [telling_iff (fun u => ⟨let ⟨n, e⟩ := Option.isSome_iff_exists.1 u; (c n (X.prompted ▸ e)).ok.2.2.2.2.2.1.2.1, d⟩) h k, s, unheard_iff z, and_assoc]; rfl
end
theorem Scores.iff {rows} {G T : Output.V → Prop} (h : Scores E rows scored x)
    (k : ∀ j < E.turns, ∀ o, Scored E j rows o x → G o ∧ (T o ↔ ∀ z ∈ telling E j, x.Zero z)) :
    (∀ o ∈ scored, G o) ∧ ((∀ o ∈ scored, T o) ↔ ClientsHeard E x) := by
  have all {l os} (h : List.Forall₂ (Scored E · rows · x) l os) (lt : ∀ j ∈ l, j < E.turns) :
      (∀ o ∈ os, G o) ∧ ((∀ o ∈ os, T o) ↔ ∀ j ∈ l, ∀ z ∈ telling E j, x.Zero z) := by
    induction h with
    | nil => simp
    | cons r _ ih => simp only [List.forall_mem_cons] at lt ⊢; exact ⟨⟨(k _ lt.1 _ r).1, (ih lt.2).1⟩, and_congr (k _ lt.1 _ r).2 (ih lt.2).2⟩
  simpa [ClientsHeard] using all h fun j m => List.mem_range.1 (List.mem_filter.1 m).1
theorem toldAt_eq {W e r i} (h : r.val e = i) : toldAt E W (update e E.row i) = (saidEx E r).val W e := by
  have spell {n} (l : List ℕ) (d : l.Nodup) (lt : ∀ b ∈ l, b < n) : ∑ b ∈ range n, (if b ∈ l then 2 ^ l.idxOf b else 0) * (Says.flagAt E b r).val W e =
      (Says.spelt (l.map (Says.flagAt E)) r).val W e := by
    induction l with
    | nil => simp [Says.spelt]
    | cons a l ih =>
      obtain ⟨u, d⟩ := List.nodup_cons.1 d; obtain ⟨v, lt⟩ := List.forall_mem_cons.1 lt
      rw [sum_congr rfl (g := fun b => (if b = a then (Says.flagAt E b r).val W e else 0) + 2 * ((if b ∈ l then 2 ^ l.idxOf b else 0) * _)) fun b _ => ?_,
        sum_add_distrib, ← mul_sum, ih d lt]
      · simp [Says.spelt, v]
      · by_cases c : b = a
        · simp [c, u]
        · simp [c, List.idxOf_cons_ne _ (Ne.symm c), pow_succ', mul_assoc]
  have sub := List.diff_sublist (List.range (Model.bit.size - 1)) Outline.unshown; have top := bit_top (E := E)
  have low (b) (m) := List.mem_range.1 (sub.subset (a := b) m)
  have := spell (n := Model.bit.size) shown (List.nodup_append.2 ⟨List.nodup_range.sublist sub, by simp, by simpa using fun b m => (low b m).ne⟩)
    (List.forall_mem_append.2 ⟨fun b m => (low b m).trans_le (Nat.sub_le ..), by simp; omega⟩)
  unfold toldAt saidEx Says.gated
  cases E.prompted.isSome <;> simp [← this, shownAt, Says.early_val, Says.flagAt, Says.entry, Cell.bits, h]
omit X in
/-- The outputs of a batch with one request a slot. -/
theorem outputs_alone [Suits] (flat : M.packed = false) {number} (h : Scores ends alone.V.rows scored x)
    (n : Is x (rowDict ends) number (toldAt ends x.W)) :
    let all := ⟨"reveal", 0, slot, [], [("verdict", 0, alone.V.telling * Tensor.fix.V number (position.diff alone.V.apart) 0)]⟩ :: scored
    (∀ o ∈ all, o.Good [Model.card]) ∧ ((∀ o ∈ all, o.True [Model.card] x.θ x.own) ↔ ClientsHeard ends x ∧ x.Zero (Says.unveilBy ends (saidEx ends))) := by
  have a := h.iff fun j lt o s => ⟨s.good lt, s.true_iff lt flat⟩; have b := reveal_said flat n (saidEx ends) fun e _ => toldAt_eq rfl
  simp only [List.forall_mem_cons]; exact ⟨⟨b.1, a.1⟩, and_comm.trans (and_congr a.2 b.2)⟩
omit X in
theorem differs_ends : ends.differs = 0 := rfl
omit X Y in
theorem classed_ends [S : Suits] (h : ∀ n ∈ M.terms.prompted, ∃ b, Behind.ok ends (floating ends n) b) : Classed ends := fun n m =>
  let ⟨_, k⟩ := h n m; ⟨k.1.1, rfl, rfl, rfl, m, k.2.2.1.2.2.1, by have := k.2.2.1.2.2.2.2; rw [Ends.Model.many] at this; omega⟩
end Readable.Direct.Dy
