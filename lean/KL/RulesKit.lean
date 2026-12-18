-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RulesKit.lean. -/
import KL.Rule
import KL.Algebra
import KL.Codes
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function

/-! ## What the claims of the rules say -/
section
variable {F : Type} [Field F] {σ : Leaves F} {ρ : Coins F} {now : ℕ} {e : Env}
theorem all_env {vs : List Var} (h : vs.Nodup) {P : List ℕ → Prop} (H : ∀ e, Ok e → P (vs.map e)) (l) (hl : In l (tops vs)) : P l := by
  obtain ⟨e, he, rfl, -⟩ := In.exists_env h hl ok_zero
  exact H e he
theorem all_env1 {v : Var} {vs : List Var} (h : (v :: vs).Nodup) {P : ℕ → List ℕ → Prop} (H : ∀ e, Ok e → P (e v) (vs.map e)) :
    ∀ i < v.top + 1, ∀ l, In l (tops vs) → P i l := fun i hi l hl =>
  all_env h (P := fun l => P (l.headD 0) l.tail) H (i :: l) (.cons (Nat.le_of_lt_succ hi) hl)
theorem all_env2 {u v : Var} (h : u ≠ v) {P : ℕ → ℕ → Prop} (H : ∀ e, Ok e → P (e u) (e v)) : ∀ i < u.top + 1, ∀ j < v.top + 1, P i j := fun i hi j hj =>
  all_env1 (vs := [v]) (by simpa using h) (P := fun i l => P i (l.headD 0)) H i hi [j] (.cons (Nat.le_of_lt_succ hj) .nil)
theorem _root_.KL.Ok.lt (he : Ok e) (v : Var) : e v < v.top + 1 := Nat.lt_succ_of_le (he v)
theorem env1_iff {v : Var} {vs : List Var} (h : (v :: vs).Nodup) {P : ℕ → List ℕ → Prop} :
    (∀ e, Ok e → P (e v) (vs.map e)) ↔ ∀ i < v.top + 1, ∀ l, In l (tops vs) → P i l :=
  ⟨all_env1 h, fun H _ he => H _ (he.lt v) _ (In.env he vs)⟩
theorem map_update {v : Var} {vs : List Var} (h : v ∉ vs) (i : ℕ) : vs.map (update e v i) = vs.map e :=
  List.map_congr_left fun _ hu => update_of_ne (ne_of_mem_of_not_mem hu h) _ _
theorem val_bound (c : ℤ) (v : Var) (fs : List Factor) : Term.val σ ρ e ⟨c, [v], fs⟩ = c * ∑ i ∈ range (v.top + 1), prodF σ ρ fs (update e v i) := rfl
theorem all_ext {P : Prop} : (∀ ρ', Ext now ρ ρ' → P) ↔ P := ⟨fun h => h ρ (.refl _ _), fun h _ _ => h⟩
theorem clip_inside {shape l : List ℕ} (h : In l shape) (x : List ℕ → F) : clip shape x l = x l := if_pos h
theorem holds_leaf {a vs ts} (h : (equal (leaf a vs) ts).Holds σ ρ now) (he : Ok e) : σ a (vs.map e) = sumT σ e ts ρ := by
  simpa using holds_equal.1 h e he ρ (.refl _ _)
theorem holds_same {a b vs} : (same a b vs).Holds σ ρ now ↔ ∀ e, Ok e → σ a (vs.map e) = σ b (vs.map e) := by
  simp [same, holds_equal, all_ext]
theorem holds_zero {a args} : (zero (.leaf a, args)).Holds σ ρ now ↔ ∀ e, Ok e → σ a (args.map (Aff.val e)) = 0 := by
  simp [zero, Claim.Holds, all_ext]
theorem holds_bits {a vs} : Claim.Holds σ ρ now ⟨[], bitTerms a vs⟩ ↔ ∀ e, Ok e → σ a (vs.map e) = 0 ∨ σ a (vs.map e) = 1 := by
  simp [bitTerms, Claim.Holds, all_ext, add_neg_eq_zero, mul_left_eq_self₀, or_comm]
theorem holds_sums {x K y q o rows} (h : (q :: o :: rows).Nodup) :
    (sums x K y q o rows).Holds σ ρ now ↔ sumsF (σ x) (σ K) (σ y) (q.top + 1) (o.top + 1) (tops rows) := by
  rw [sumsF, ← env1_iff h.of_cons]
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  simp [sums, holds_equal, all_ext, val_bound, map_update h.1.2, Ne.symm h.1.1]
theorem holds_picked {C a d q rows} {M : Factor} (h : q ∉ rows) : (picked C M a d q rows).Holds σ ρ now ↔ ∀ e, Ok e → ∀ ρ', Ext now ρ ρ' →
    σ C (e d :: rows.map e) = ∑ i ∈ range (q.top + 1), M.1.val σ ρ' (M.2.map (Aff.val (update e q i))) * σ a (i :: rows.map e) := by
  simp [picked, holds_equal, val_bound, map_update h]
theorem holds_agree {M a b off s i rows} (h : (s :: i :: rows).Nodup) (H : (agree M a b off s i rows).Holds σ ρ now) :
    agreeF (σ M) (σ a) (σ b) (s.top + 1) off (i.top + 1) (tops rows) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  refine all_env1 (by simp [h]) fun e he => ?_
  simpa [agree, val_bound, map_update h.2.1, h.1.1, add_neg_eq_zero] using H e he ρ (.refl _ _)
theorem holds_folded {a b q j rows} {hd : Head} {w : ℕ → F} (h : (j :: q :: rows).Nodup) (hw : ∀ i < j.top + 1, hd.val σ ρ [i] = w i)
    (H : (folded a (hd, [var j]) b q j rows).Holds σ ρ now) : ∀ i < q.top + 1, ∀ l, In l (tops rows) → σ a (i :: l) = foldF w j.top (σ b) (i :: l) := by
  refine all_env1 h.of_cons fun e he => (holds_leaf H he).trans ?_
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  simp only [sumT_cons, sumT_nil, val_bound, foldF, add_zero, Int.cast_one, one_mul]
  exact sum_congr rfl fun i hi => by simp [hw i (mem_range.1 hi), map_update h.1.2, Ne.symm h.1.1]
theorem holds_evaluated {f x w i s col} (h : [col, i, s].Nodup) (H : (evaluated f x w i s col).Holds σ ρ now) :
    ∀ a < i.top + 1, ∀ b < s.top + 1, σ f [a, b] = evalF (fun c => σ w [c, b]) (col.top + 1) (σ x [a]) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  refine all_env2 h.2.1.1 fun e he => (holds_leaf H he).trans ?_
  simp [val_bound, evalF, Ne.symm h.1.1, Ne.symm h.1.2.1]
theorem holds_answered {skip f x w i s} {col : Var} (h : [col.past skip, i, s].Nodup) (le : skip ≤ col.top) (H : (answered skip f x w i s col).Holds σ ρ now) :
    ∀ a < i.top + 1, ∀ b < s.top + 1, σ f [a, b] = pastF (fun c => σ w [c, b]) skip (col.top + 1) (σ x [a]) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  refine all_env2 h.2.1.1 fun e he => (holds_leaf H he).trans ?_
  rw [pastF, show col.top + 1 - skip = (col.past skip).top + 1 from Nat.sub_add_comm le]
  simp [val_bound, Ne.symm h.1.1, Ne.symm h.1.2.1]
theorem holds_mixed {a b lo₀ c f lo i s j k} (h : [j, i, s].Nodup) (H : (mixed a b lo₀ c f lo i s j k).Holds σ ρ now) : ∀ x < i.top + 1, ∀ y < s.top + 1,
    σ a [x, y] = σ b [x, lo₀ + y] + c * ∑ z ∈ range (j.top + 1), ρ k ((j.top + 1) * y + z) * σ f [x, lo + z] := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  refine all_env2 h.2.1.1 fun e he => (holds_leaf H he).trans ?_
  simp [val_bound, Ne.symm h.1.1, Ne.symm h.1.2.1]
theorem inShape_val {args shape} (h : inShape args shape) (he : Ok e) : In (args.map (Aff.val e)) shape := by
  rw [inShape, In, List.forall₂_map_left_iff] at h
  exact List.forall₂_map_left_iff.2 (h.imp fun a _ h => (a.val_le he).trans h)
theorem sum_hot {n i : ℕ} (hi : i < n) {m : ℕ → F} (hm : ∀ j, m j = if j = i then 1 else 0) (f : ℕ → F) : ∑ j ∈ range n, m j * f j = f i := by
  simp [hm, hi]
end

variable {p : ℕ} [Big p] (G : Ground p) (σ : Leaves (ZMod p)) (ρ : Coins (ZMod p)) (now : ℕ)
/-- What is given holds if what is needed does. -/
def Sound (o : Option (Props × Props)) : Prop := ∀ needs gives, o = some (needs, gives) → needs.Holds G σ ρ now → gives.Holds G σ ρ now
variable {G σ ρ now}
theorem sound_some {needs gives : Props} (h : needs.Holds G σ ρ now → gives.Holds G σ ρ now) : Sound G σ ρ now (some (needs, gives)) := by
  rintro _ _ ⟨⟩; exact h
theorem sound_when {c : Prop} [Decidable c] {needs gives : Props} (h : c → needs.Holds G σ ρ now → gives.Holds G σ ρ now) :
    Sound G σ ρ now (when c needs gives) := by
  unfold when; split
  exacts [sound_some (h ‹_›), fun _ _ h => by cases h]
/-- Opens lists of claims and debts. -/
scoped macro "props" : tactic => `(tactic| simp only [Props.Holds, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, true_and,
  true_imp_iff, Debt.Holds, closeAt, nearAt, Close.Holds, and_imp])
end KL.RulesKit
