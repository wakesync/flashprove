-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ClassWorked.lean: a classifier on a model with a shut row. -/
import KL.ClassHears
import KL.ModelWorked
namespace KL.Behind
open Finset Function Spec Ends Model Request
variable {S : Model} {W : World} {e : Env} {c s t : ℕ}
/-- No question ends at the shut row. -/
theorem unshut (ok : S.ok) (q : S.question ≠ 0) (H : (twofold S S.branch).rules.Hold W) (h : Here S c s t e) (one : S.closing.val W e = 1) (z : S.shut ≠ 0) : t ≠ S.shut := fun k => by
  have G : S.markRules.Hold W ∧ S.patternRules.Hold W := by
    unfold twofold at H; dsimp only at H; split_ifs at H
    · have G := Watches.of (S := S) (s := 0) (Rules.Hold.of_all H (by simp [q])); exact ⟨G.marks, G.patterns⟩
    have G := H.of_all (List.mem_append_right _ (.head _)); exact ⟨G.of_all (.head _), G.of_all (.tail _ (.head _))⟩
  have a := (G.1.of_all (.tail _ (.tail _ (.head _))) e h.ok).zero _ (by rw [shutting, if_neg z]; exact .head _)
  have B : Bits ((S.rowCell "safeguard/judged" 40 [.on [two]]).bits W (update e two 1)) 1 := by
    have P := G.2; have o := h.ok.update (v := two) (i := 1) le_rfl
    unfold patternRules at P; split at P; exacts [(P _ o).bitsOf (.head _), (P.of_all (.tail _ (.tail _ (.head _))) _ o).bitsOf (.tail _ (.head _))]
  have b := B.le one_pos
  rw [byPosition_flat ok, Ex.val_mul, Ex.val_add, one] at a
  simp [h.row, k, planes] at a b
  have := zero_of_le a (by omega) (by omega); omega
theorem twofold_worked (b b') (e : Branch.rules b = Branch.rules b') : (twofold S.worked b).rules = (twofold S b').rules := by
  refine if_congr .rfl e ?_
  unfold parted; congr 2
theorem worked_parts : (twofold S.worked S.worked.branch).Format = (twofold S S.branch).Format ∧ S.worked.branch.data = S.branch.data :=
  have one (S : Model) : (twofold S S.branch).Format = S.Format ∧ S.branch.data = S.body.data S.toBatch ++ S.data := ⟨rfl, rfl⟩
  ⟨(one _).1.trans ((show S.worked.Format = S.Format from rfl).trans (one _).1.symm), (one _).2.trans ((show S.worked.body.data S.worked.toBatch ++ S.worked.data = S.body.data S.toBatch ++ S.data from rfl).trans (one _).2.symm)⟩
theorem worked_rules : S.worked.branch.rules = S.branch.rules :=
  have one (S : Model) : S.branch.rules = S.rules := rfl
  (one _).trans ((show S.worked.rules = S.rules from rfl).trans (one _).symm)
theorem hears_worked (ag : S.Agrees) (ok : S.ok) (q : S.question ≠ 0) (cold : S.heats = 0) (f : S.worked.body.ForcedOn S.toBatch S.Lined) (lim : S.worked.Limited) (last : S.shut ≠ 0 → S.rows ≤ S.shut + 1) (n) {L} (hp : S.prompted = some L)
    (k : parts S) (two : S.slots = 2 * half S) (mid : ∃ j < S.turns, S.first j = half S) :
    Hears S (ints S n) (fun w => Beats (S.facing S.expects) (S.logits w)) (fun _ => True) (twofold S S.branch) (Based S.branch.data) := by
  have Y := hears (S := S.worked) ok q cold f lim n hp k two mid; have same := twofold_worked (S := S) S.worked.branch S.branch worked_rules
  refine ⟨Y.still, named_ints q, fun _ => rfl,
    fun W c s r hc hs V O G F H u t e k => Y.client W c s r hc hs V O ((congrArg (Based · W) worked_parts.2).mpr G) ((congrFun worked_parts.1 _).mpr F) ((congrArg (Rules.Hold · W) same).mpr H) u t e ⟨k.ok, k.card, k.slot, k.row⟩, fun W c s l hc hs l0 l1 G F H u tk cl => ?_⟩
  have := Y.answer W c s l hc hs l0 l1 ((congrArg (Based · W) worked_parts.2).mpr G) ((congrFun worked_parts.1 _).mpr F) ((congrArg (Rules.Hold · W) same).mpr H) u (fun t ht e k => tk t ht e ⟨k.ok, k.card, k.slot, k.row⟩) fun e k => cl e ⟨k.ok, k.card, k.slot, k.row⟩
  obtain ⟨e, h⟩ := here (t := l.length - 1) hc hs.2 (by omega)
  unfold Beats at this ⊢; rwa [ag.logits fun z => by have := unshut ok q H h (cl e h).1 z; have := last z; omega] at this
theorem owes_worked {p P b} {M : Bridge.Modes p} {X : Data} (ag : S.Agrees) (ok : S.ok) (f : S.worked.body.ForcedOn S.toBatch S.Lined) (lim : S.worked.Limited) (k : parts S) (two : S.slots = 2 * half S) (mid : ∃ j < S.turns, S.first j = half S)
    (e : (b.Format, b.claim, b.IsRight) = (S.Format, S.claim, S.IsRight)) (given : ∀ W, Based (b.data ++ X) W → Based S.branch.data W) (plain : ∀ m r, M.own m r = r.own S.toTerms)
    (h : Bridge.OwesIf P (fun _ => True) b M (fun _ => X) S.toTerms (S.cards * S.slots) (2 ^ S.flags)) : Bridge.OwesIf P (fun _ => True) (twofold S b) M (fun _ => X) S.toTerms (S.cards * half S) (2 ^ S.flags) := by
  simp only [Prod.mk.injEq] at e
  have same := twofold_worked (S := S) { b with IsRight := S.worked.IsRight } b rfl
  have y := owes_first (S := S.worked) (b := { b with IsRight := S.worked.IsRight }) ok f lim k two mid (by rw [ag.claim, ← e.2.1, show S.worked.Format = b.Format from e.1.symm]) (fun W g => (congrArg (Based · W) worked_parts.2).mpr (given W g)) plain
    ⟨h.format, h.one, h.claim, fun m W W' i x y v a c V d g j l n o r s u => (congrFun (ag.valid V) v).mpr (e.2.2 ▸ h.right m W W' i x y v a c V d g j l n o r s u)⟩
  exact ⟨y.format, y.one, fun m W i x z a V O D F H => y.claim m W i x z a V O D F ((congrArg (Rules.Hold · W) same).mpr H),
    fun m W W' i x z v a c V d g j l n o r s u => (congrFun₃ (congrFun₂ e.2.2 ..) ..).mpr ((congrFun (ag.valid V) v).mp (y.right m W W' i x z v a c V d g j l n o ((congrArg (Rules.Hold · W) same).mpr r) ((congrArg (Rules.Hold · W') same).mpr s) u))⟩
end KL.Behind
