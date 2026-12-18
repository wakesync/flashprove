-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HidesPad.lean: answers that skip the first columns, and tails that take any values at columns and answers (after ePrint 2026/391, sections 9.1 and 9.2). -/
import KL.HidesSim
import KL.RulesKit
import KL.Decode
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function RulesKit CodesKit
variable {p : ℕ} [Big p]

@[simp] theorem beyond_zero (w : List ℕ → ZMod p) : beyond 0 w = w := funext fun _ => if_pos (Nat.zero_le _)
theorem answersF_eq (C : Code) (rows : ℕ) (z w : List ℕ → ZMod p) : answersF C rows z w = encoded 2 C.len rows z (beyond C.skip w) :=
  congrArg _ (funext fun _ => pastF_cut ..)
theorem evalF_split {k T : ℕ} (le : k ≤ T) (w : ℕ → ZMod p) (x : ZMod p) : evalF w T x = evalF w k x + pastF w k T x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [evalF, sum_range_add, pastF, Nat.add_sub_cancel_left]; rfl
/-- **The pad.** A tail of T entries takes the values of any load at the points X, and without its first k entries at the points Z. -/
theorem pad_reaches (T k : ℕ) (X Z : Finset (ZMod p)) (few : k = 0 ∧ #(X ∪ Z) ≤ T ∨ #X ≤ k ∧ #Z + k ≤ T) (m : ℕ) (a : ℕ → ZMod p) :
    ∃ u : ℕ → ZMod p, (∀ x ∈ X, evalF u T x = ∑ c ∈ range m, a c * x ^ (T + c)) ∧ ∀ x ∈ Z, pastF u k T x = ∑ c ∈ range m, a c * x ^ (T + c) := by
  rcases few with ⟨rfl, few⟩ | ⟨fx, fz⟩
  · obtain ⟨u, hu⟩ := tail_reaches T _ few fun x => ∑ c ∈ range m, a c * x ^ (T + c)
    exact ⟨u, fun x hx => hu x (mem_union_left _ hx), fun x hx => (pastF_zero ..).trans (hu x (mem_union_right _ hx))⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ T by omega)
  obtain ⟨hi, hhi⟩ := tail_reaches n Z (by omega) fun x => ∑ c ∈ range m, a c * x ^ (n + c)
  obtain ⟨lo, hlo⟩ := tail_reaches k X fx fun x => ∑ c ∈ range m, a c * x ^ (k + n + c) - x ^ k * evalF hi n x
  have past x : pastF (fun c => if c < k then lo c else hi (c - k)) k (k + n) x = x ^ k * evalF hi n x := by
    rw [pastF, evalF, mul_sum, Nat.add_sub_cancel_left]
    exact sum_congr rfl fun c _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left, pow_add]; ring
  refine ⟨fun c => if c < k then lo c else hi (c - k), fun x hx => ?_, fun x hx => ?_⟩
  · rw [evalF_split (Nat.le_add_right k n), past, ← eq_sub_iff_add_eq, ← hlo x hx]
    exact sum_congr rfl fun c hc => by simp only [if_pos (mem_range.1 hc)]
  · rw [past, hhi x hx, mul_sum]
    exact sum_congr rfl fun c _ => by rw [add_assoc, pow_add x k]; ring
theorem past_joined {T len cnt r k : ℕ} (hT : T < len) (hk : k ≤ T) (hr : r < cnt) (τ load : List ℕ → ZMod p) (x : ZMod p) : pastF (fun c => joined T len cnt τ load [c, r]) k len x =
    pastF (fun c => τ [c, r]) k T x + ∑ c ∈ range (len - T), load [c, r] * x ^ (T + c) := by
  have key {c} (hc : c < len) : joined T len cnt τ load [c, r] = if c < T then τ [c, r] else load [c - T, r] := clip_in _ (In.pair (by omega) (by omega))
  rw [pastF, pastF, show range (len - k) = range (T - k + (len - T)) by congr 1; omega, sum_range_add]
  congr 1 <;> refine sum_congr rfl fun c hc => ?_ <;> have := mem_range.1 hc <;> rw [key (by omega)]
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), show k + (T - k + c) = T + c by omega, Nat.add_sub_cancel_left]
/-- The copy's answers, as the plans make them. -/
theorem Programs.answering_val {S : Programs} (short : S.code.skip < S.code.len) (z ω rand) (σ : Leaves (ZMod p)) (ρ) :
    (S.answering z).val ω rand σ ρ = answersF S.code S.rows (σ z) (σ copyVal) := by
  unfold Programs.answering; dsimp only; split
  next e => rw [answersF_eq, e, beyond_zero, How.val, Nat.sub_add_cancel (show 1 ≤ S.code.len by omega)]; rfl
  refine clip_congr fun l hl => ?_
  obtain ⟨a, -, b, -, rfl⟩ := In.two hl
  rw [pastF, show S.code.len - S.code.skip = S.code.len - 1 - S.code.skip + 1 by omega]
  simp [val_bound, envAt]
theorem answered_holds {σ : Leaves (ZMod p)} {ρ now f x w rows} {C : Code} (short : C.skip < C.len) (H : σ f = answersF C rows (σ x) (σ w)) :
    (answered C.skip f x w ⟨1, 2⟩ ⟨rows - 1, 1⟩ ⟨C.len - 1, 0⟩).Holds σ ρ now := by
  refine holds_equal.2 fun e he r _ => ?_
  have : answersF C rows (σ x) (σ w) [e ⟨1, 2⟩, e ⟨rows - 1, 1⟩] = _ := clip_in _ (In.pair (he ⟨1, 2⟩) (he ⟨rows - 1, 1⟩))
  rw [pastF, show C.len - C.skip = C.len - 1 - C.skip + 1 by omega] at this
  simp [H, this, val_bound, Var.past]
theorem View.reach_le (view : View) (f T) : view.reach f T ≤ T := by unfold View.reach padRoom; split_ifs <;> omega
theorem View.reach_room {view : View} {f T n} (h : view.weight f * (view.answers.filter (·.2.1 = f)).length + n ≤ view.reach f T) :
    view.skip f = 0 ∨ (view.answers.filter (·.2.1 = f)).length = 0 ∧ n = 0 ∨ n ≤ view.skip f ∧ view.weight f * (view.answers.filter (·.2.1 = f)).length + view.skip f ≤ T := by
  have := Nat.le_mul_of_pos_left (view.answers.filter (·.2.1 = f)).length (show 0 < view.weight f from Nat.succ_pos _)
  unfold View.reach padRoom at h; split_ifs at h <;> omega
/-- The answers of a proof's own word, as the plans make them. -/
theorem pastTerm_val {k x w} {i s c : Var} (apart : [c, i, s].Nodup) (ω rand) (σ : Leaves (ZMod p)) (ρ) :
    (How.body [i, s] [] [⟨1, [c], pastTerm k x w i s c⟩]).val ω rand σ ρ = encoded (i.top + 1) (k + c.top + 1) (s.top + 1) (σ x) (beyond k (σ w)) := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at apart
  refine clip_congr fun l hl => ?_
  obtain ⟨a, -, b, -, rfl⟩ := In.two hl
  refine Eq.trans ?_ (pastF_cut (fun c => σ w [c, b]) ..)
  rw [pastF, show k + c.top + 1 - k = c.top + 1 by omega]
  simp [val_bound, envAt, pastTerm, Ne.symm apart.1.1, Ne.symm apart.1.2.1, apart.2.1.1]
end KL
