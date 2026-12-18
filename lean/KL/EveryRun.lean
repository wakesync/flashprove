-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryRun.lean: a layer's device computes the function's attention. -/
import KL.EveryBody
import KL.EveryTilesOk
namespace KL.Every
open Finset Spec Ints Ten
variable {B : Batch} {t i : ℕ} {S : Settings} {P : Plan}
theorem Widths.weight (x : Widths) (A : Soft) : (x.soft A).weight = A.weight ∧ (x.soft A).octave = A.octave := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _ | _, _⟩ := A <;> exact ⟨rfl, rfl⟩
/-- A run starts at the row's chunk, or at 0. -/
theorem opening_eq (k : ok S P B) (hi : i < S.layers.size) (ht : t < 32 * B.spans) (j : ((longer S).join (i + 1)).weights ≠ []) : let G := longer S
    G.keys * (device S P (i + 1)).opening G.keys t = if (S.block (i + 1)).rotary then t - t % G.chunk else 0 := by
  obtain ⟨⟨-, -, z, ⟨n, K, c⟩, -⟩, o⟩ := of_decide_eq_true k
  have l : (P.at (i + 1)).own.getLastD 0 = (site S B).chunks := by
    have := (of_decide_eq_true (of_decide_eq_true (o i hi).2.2.2.1).1).2; have c := (of_decide_eq_true (o i hi).2.2.2.1).2.2.2.2.2
    change _ = some (site S B).chunks at this; change _ < (site S B).chunks at c
    rcases u : (P.at (i + 1)).own with _ | ⟨a, l⟩ <;> rw [u] at this; exacts [absurd (Option.some.inj this) c.ne, by simpa [List.getLast?_cons] using this]
  have s : B.spans = _ := z.sizes.1; have p : 0 < (longer S).keys := by have := z.2.2.2.1; omega
  have lt : t < (longer S).keys * (site S B).chunks := by rw [← n, mul_assoc, ← s]; exact ht
  have u : t / (longer S).keys / (site S B).chunks = 0 := Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul lt)
  simp only [Device.opening, device, run, if_neg j, l, c, Nat.mul_div_cancel_left _ p]
  split_ifs; swap; · simp [u]
  rcases le_total K (site S B).chunks with h | h
  · rw [min_eq_left h, ← mul_assoc, Nat.div_div_eq_div_mul]; exact Nat.eq_sub_of_add_eq (Nat.div_add_mod ..)
  · rw [min_eq_right h, u, Nat.mod_eq_of_lt (lt.trans_le (Nat.mul_le_mul_left _ h))]; simp
theorem device_attend (k : ok S P B) (hi : i < S.layers.size) (ht : t < 32 * B.spans) (σ s v) : let L := S.block (i + 1); let G := longer S; let J := G.join (i + 1)
    (device S P (i + 1)).attend (siteAt S B (i + 1)).skip (32 * (site S B).spans) t σ s v =
      (if t < G.chunk then inside L.soft G.chunk else (if J.weights = [] then inside L.soft else since L.soft J (if L.rotary then t - t % G.chunk else 0)) G.keys) t σ s v := by
  have w := (P.at (i + 1)).weight (S.block (i + 1)).soft; have o := opening_eq k hi ht; obtain ⟨⟨-, -, -, ⟨n, d⟩, -⟩, l⟩ := of_decide_eq_true k
  rw [n, Device.attend]; dsimp only [siteAt]
  by_cases j : ((longer S).join (i + 1)).weights = []
  · simp only [j, if_true, mul_zero, Nat.not_lt_zero, if_false, device, Option.elim, (l i hi).2.2.2.2 j, ite_self, inside, Soft.attend, w.1]; rfl
  simp only [j, if_false, Nat.mul_div_cancel' d]
  by_cases y : t < (longer S).chunk <;> simp only [y, if_true, if_false]
  · simp only [device, inside, Soft.attend, w.1]; rfl
  · rw [o j]; simp only [device, if_neg j, Option.elim, since, across, joined, part, level, drop, w.1, w.2]; rfl
end KL.Every
