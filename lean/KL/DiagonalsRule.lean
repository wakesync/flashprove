-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DiagonalsRule.lean: the rule on five diagonals. -/
import KL.RulesKit
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {book : Book} {facts : List Fact}
theorem turn_sum (f : ℕ → ZMod p) {a : ℕ} (ha : a < 256) :
    ∑ j ∈ range 128, (if a = j then 1 else 0) * f j + ∑ j ∈ range 128, (if a = 128 + j then 1 else 0) * f j = f (a % 128) := by
  rw [← sum_add_distrib, ← sum_hot (Nat.mod_lt a (by norm_num : 0 < 128)) (fun _ => rfl) f]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  split_ifs <;> first | omega | simp
theorem holds_turned {S B d i j col} (h : [j, d, i, col].Nodup) (hd : d.top = 4) (hi : i.top = 127) (hj : j.top = 127)
    (H : (equal (leaf S [d, i, col]) (turned B d i j col)).Holds σ ρ now) {e : Env} (he : Ok e) :
    σ S [e d, e i, e col] = σ B [(e i + diagonal (e d)) % 128, e col] := by
  refine (holds_leaf H he).trans ?_
  simp only [List.nodup_cons, List.mem_cons, not_or] at h
  have h1 := he d
  have h2 := he i
  have key (k w : ℕ) : Term.val σ ρ e ⟨1, [j], [(.tie 0, [var d, num k]), (.tie 0, [shift (diagonal k) i, shift w j]), leaf B [j, col]]⟩ =
      (if e d = k then 1 else 0) * ∑ n ∈ range 128, (if e i + diagonal k = w + n then 1 else 0) * σ B [n, e col] := by
    rw [val_bound, hj, Int.cast_one, one_mul, mul_sum]
    exact sum_congr rfl fun n _ => by simp [Ne.symm h.1.1, Ne.symm h.1.2.1, Ne.symm h.1.2.2.1, add_comm]
  rw [← turn_sum (fun n => σ B [n, e col]) (show e i + diagonal (e d) < 256 by
    have : ∀ k ≤ 4, diagonal k ≤ 11 := by decide
    have := this (e d) (hd ▸ h1); omega)]
  simp only [turned, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    sumT_cons, sumT_nil, key, zero_add]
  rw [hd] at h1
  generalize e d = k at h1
  interval_cases k <;> simp only [reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, one_ne_zero, zero_ne_one,
    zero_mul, one_mul, zero_add, add_zero]
theorem byDiagonals_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {y Z A B S row col d i j R} :
    Sound G σ ρ now ((Rule.byDiagonals y Z A B S row col d i j R).apply book facts) :=
  sound_when fun ⟨h1, hd, hi, hj, h2⟩ => by
    props
    refine fun hz hs hw => hf _ h1 ?_
    have := all_env (vs := [d, i]) (h2.sublist (by simp)) (P := fun l => ∃ n : ℤ, -(R : ℤ) ≤ n ∧ n ≤ R ∧ ∑ a ∈ range (row.top + 1), ∑ b ∈ range (col.top + 1),
      σ y [a, b] * (σ A [l.getD 1 0, a] * σ B [(l.getD 1 0 + diagonal (l.headD 0)) % 128, b]) = n) fun e he => by
      have := hw _ (In.env he [d, i])
      rw [holds_leaf hz he] at this
      have hs := fun e => @holds_turned p _ σ ρ now S B d i j col (by simp only [List.nodup_cons, List.mem_cons, not_or] at h2 ⊢; grind) hd hi hj hs e
      simp only [List.nodup_cons, List.mem_cons, not_or] at h2
      obtain ⟨⟨a, b, c, -⟩, ⟨b', c', -⟩, -⟩ := h2
      refine this.imp fun n hn => ⟨hn.1, hn.2.1, Eq.trans (Eq.symm ?_) hn.2.2⟩
      simp only [sumT_cons, sumT_nil, Term.val, sumOver, add_zero, Int.cast_one, one_mul]
      refine sum_congr rfl fun x hx => sum_congr rfl fun z hz => ?_
      have := hs _ ((he.update (Nat.le_of_lt_succ (mem_range.1 hx))).update (Nat.le_of_lt_succ (mem_range.1 hz)))
      simp [Ne.symm b, Ne.symm c, Ne.symm b', Ne.symm c'] at this
      simp [a, Ne.symm b, Ne.symm c, Ne.symm b', Ne.symm c', this]
    simpa only [withinF, tops, List.map_cons, List.map_nil, hd, hi] using this
end KL.RulesKit
