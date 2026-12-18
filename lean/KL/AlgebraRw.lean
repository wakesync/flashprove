-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AlgebraRw.lean: a rewrite keeps a term's value. -/
import KL.Sums
set_option linter.unusedSectionVars false
namespace KL
open Finset Function
variable {F : Type} [CommRing F] {σ : Leaves F} {ρ : Coins F} {e : Env}

theorem Term.val_last {t : Term} {v : Var} (h : t.bound.getLast? = some v) :
    t.val σ ρ e = t.coef * sumOver t.bound.dropLast (fun e => ∑ i ∈ range (v.top + 1), prodF σ ρ t.fs (update e v i)) e := by
  rw [Term.val, ← List.dropLast_append_getLast? v h, List.dropLast_concat, sumOver_append]; rfl
theorem Term.val_put (t : Term) (v : Var) {vs : List Var} (a : Aff) (h : ∀ u ∈ vs, u ∉ t.vars) :
    (t.put v vs a).val σ ρ e = t.coef * sumOver t.bound.dropLast (fun e => sumOver vs (fun e' => prodF σ ρ t.fs (update e v (a.val e'))) e) e := by
  simp only [Term.val, Term.put, sumOver_append]
  congr 2
  funext e
  refine sumOver_ext _ _ fun e' he' => ?_
  rw [prodF_sub, val_update_var]
  refine prodF_env _ fun u hu => ?_
  by_cases huv : u = v
  · simp [huv]
  · rw [update_of_ne huv, update_of_ne huv, he' u fun x => h u x hu]
theorem Term.val_fs (t : Term) {fs : List Factor} (he : Ok e) (h : ∀ e, Ok e → prodF σ ρ fs e = prodF σ ρ t.fs e) :
    sumT σ e [⟨t.coef, t.bound, fs⟩] ρ = t.val σ ρ e := by
  simp only [sumT_cons, sumT_nil, add_zero, Term.val]
  rw [sumOver_congr _ he fun e' he' _ => h e' he']

theorem div_high {m n a b : ℕ} (h : m ≤ n) (hb : b < 2 ^ m) : (2 ^ m * a + b) / 2 ^ n = a / 2 ^ (n - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hb]; simp
theorem div_low {m n a b : ℕ} (h : n ≤ m) : (2 ^ m * a + b) / 2 ^ n = 2 ^ (m - n) * a + b / 2 ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_assoc, Nat.mul_add_div (by positivity)]; simp
theorem div_low_lt {m n b : ℕ} (h : n ≤ m) (hb : b < 2 ^ m) : b / 2 ^ n < 2 ^ (m - n) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [pow_add, mul_comm] using hb
theorem ite_and_one (p q : Prop) [Decidable p] [Decidable q] : (if p ∧ q then (1 : F) else 0) = (if p then 1 else 0) * if q then 1 else 0 := by
  by_cases p <;> by_cases q <;> simp [*]

theorem Rw.sound {t : Term} {ts} {r : Rw} (h : r.apply t = some ts) (he : Ok e) : sumT σ e ts ρ = t.val σ ρ e := by
  induction r generalizing t ts with
  | rename w =>
    simp only [apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨v, hv, h1, rfl⟩ := h
    rw [sumT_cons, Term.val_put _ _ _ (by simpa using h1), Term.val_last hv]
    simp [sumOver]
  | copy a w fs =>
    simp only [apply, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := h
    simp only [sumT_cons, sumT_nil, add_zero, Term.val, sumOver_append]
    refine congrArg _ (sumOver_congr _ he fun e he _ => ?_)
    rw [← prodF_same h3, prodF_sub, val_update_var]
    simp [sumOver, a.val_update h1, Nat.lt_succ_of_le ((a.val_le he).trans h2)]
  | order bound fs =>
    simp only [apply, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨h1, -, h3⟩, rfl⟩ := h
    simp only [sumT_cons, sumT_nil, add_zero, Term.val, sumOver_perm _ h1]
    congr 2
    exact funext fun e => h3.elim prodF_perm (prodF_same · e)
  | split v1 v2 =>
    simp only [apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨v, hv, ⟨h1, h2, h3, h4⟩, rfl⟩ := h
    rw [sumT_cons, Term.val_put _ _ _ (by simp [h3, h4]), Term.val_last hv]
    simp [sumOver, h1, sum_range_mul, update_of_ne h2]
  | cut v1 v2 =>
    simp only [apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨v, hv, ⟨h1, h3, h4⟩, rfl⟩ := h
    rw [sumT_cons, sumT_cons, Term.val_put _ _ _ (by simp [h3]), Term.val_put _ _ _ (by simp [h4]), Term.val_last hv]
    simp only [show v.top + 1 = v1.top + 1 + (v2.top + 1) by omega, sum_range_add _ (v1.top + 1), sumOver_add]
    simp [sumOver, mul_add]
  | single =>
    simp only [apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨v, hv, h1, rfl⟩ := h
    rw [sumT_cons, Term.val_put _ _ _ (by simp), Term.val_last hv]
    simp [h1]
  | count =>
    simp only [apply, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨v, hv, h1, rfl⟩ := h
    have (e : Env) (i) : prodF σ ρ t.fs (update e v i) = prodF σ ρ t.fs e := prodF_env _ fun u hu => update_of_ne (ne_of_mem_of_not_mem hu h1) _ _
    rw [sumT_cons, Term.val_last hv]
    simp only [this, sum_const, card_range, nsmul_eq_mul, sumOver_mul, Term.val, sumT_nil]
    push_cast; ring
  | untie =>
    simp only [apply] at h
    split at h
    · rename_i n a b fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      refine t.val_fs he fun e he => ?_
      rcases h1 with h1 | ⟨h1, h2⟩
      · simp [hf, Aff.same_val h1 e]
      · simp [hf, Nat.div_eq_of_lt ((a.val_le he).trans_lt h1), Nat.div_eq_of_lt ((b.val_le he).trans_lt h2)]
    · rename_i k as fs hf
      obtain rfl := Option.some.inj h
      exact t.val_fs he fun e he => by simp [hf]
    · simp at h
  | vanish =>
    simp only [apply] at h
    split_ifs at h with h0
    · obtain rfl := Option.some.inj h
      simp [Term.val, h0]
    split at h
    · rename_i a b fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      rw [Term.val, sumOver_eq_zero _ he fun e he _ => ?_]
      · simp
      · have := a.val_le he; have := b.val_le he; have := a.c_le e; have := b.c_le e
        simp [hf, show a.val e ≠ b.val e by omega]
    · simp at h
  | retie a' b' =>
    simp only [apply] at h
    split at h
    · rename_i a b fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      refine t.val_fs he fun e he => ?_
      have : a'.val e = b'.val e ↔ a.val e = b.val e := by
        rcases h1 with h1 | h1 <;> have := Aff.same_val h1 e <;> simp only [Aff.val_add] at this <;> omega
      simp [hf, this]
    · simp at h
  | digits base a1 a2 b1 b2 =>
    simp only [apply] at h
    split at h
    · rename_i a b fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      refine t.val_fs he fun e he => ?_
      have h1 := parts_val h1 he; have h2 := parts_val h2 he
      simp only [hf, prodF_cons, List.map, Head.val_tie, pow_zero, Nat.div_one, h1.1, h2.1, digit_eq h1.2 h2.2, ite_and_one, mul_assoc]
    · simp at h
  | high m a1 a2 b1 b2 =>
    simp only [apply] at h
    split at h
    · rename_i n a b fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨⟨h0, h1, h2⟩, rfl⟩ := h
      refine t.val_fs he fun e he => ?_
      have h1 := parts_val h1 he; have h2 := parts_val h2 he
      simp only [hf, prodF_cons, List.map, Head.val_tie, h1.1, h2.1, div_high h0 h1.2, div_high h0 h2.2]
    · simp at h
  | low m a1 a2 b1 b2 =>
    simp only [apply] at h
    split at h
    · rename_i n a b fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨⟨h0, h1, h2⟩, rfl⟩ := h
      refine t.val_fs he fun e he => ?_
      have h1 := parts_val h1 he; have h2 := parts_val h2 he
      simp only [hf, prodF_cons, List.map, Head.val_tie, pow_zero, Nat.div_one, h1.1, h2.1, div_low h0,
        digit_eq (div_low_lt h0 h1.2) (div_low_lt h0 h2.2), ite_and_one, mul_assoc]
    · simp at h
  | bitOf m a1 a2 =>
    simp only [apply] at h
    split at h
    · rename_i k b a fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      refine t.val_fs he fun e he => ?_
      have h1 := parts_val h1 he
      split_ifs with hb
      · have : (2 ^ (m - b) * a1.val e + a2.val e / 2 ^ b) % 2 = a2.val e / 2 ^ b % 2 := by
          rw [show m - b = m - b - 1 + 1 by omega, pow_succ', mul_assoc, Nat.mul_add_mod]
        simp only [hf, prodF_cons, List.map, Head.val_bit, h1.1, div_low hb.le, this]
      · simp only [hf, prodF_cons, List.map, Head.val_bit, h1.1, div_high (not_lt.1 hb) h1.2]
    · simp at h
  | bitAt =>
    simp only [apply] at h
    split at h
    · rename_i k b a fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have key (e : Env) (he : Ok e) : a.val e / 2 ^ b = a.c / 2 ^ b :=
        le_antisymm (h1 ▸ Nat.div_le_div_right (a.val_le he)) (Nat.div_le_div_right (a.c_le e))
      split_ifs with hb
      · exact t.val_fs he fun e he => by simp [hf, key e he, hb]
      · simp only [sumT_cons, sumT_nil, add_zero, Term.val, Int.cast_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← sumOver_sub]
        exact congrArg _ (sumOver_congr _ he fun e he _ => by simp [hf, key e he, hb, sub_mul])
    · rename_i k fs hf
      obtain rfl := Option.some.inj h
      exact t.val_fs he fun e he => by simp [hf, Aff.val]
    · simp at h
  | powers =>
    simp only [apply] at h
    split at h
    · rename_i k i as k' j bs fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact t.val_fs he fun e he => by simp [hf, pow_add, mul_assoc]
    · rename_i id a as id' b bs fs hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact t.val_fs he fun e he => by simp [hf, pow_add, mul_assoc]
    · simp at h
  | back t' r ih =>
    simp only [apply, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simpa using (ih h1).symm
end KL
