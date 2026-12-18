-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBf16MixedStored.lean: the scalars of Mamba2 and the latent MoE, but for blockQuantize (KL/ReadBf16Mixed), equal those of KL.Bf16 and KL.Bf16.Mix. -/
import KL.EvalBf16MixedScalars
import KL.MixScanF
namespace KL.Eval.Bf16
open KL.Bf16 (Knot knots)
open KL.Bf16.Mix
/-- Among adjacent intervals, the one that holds c is the last that starts at or under c. -/
theorem last_start {α} (s e : α → ℤ) (P : α → Bool) (c : ℤ) (hP : ∀ k, s k ≤ c → (P k ↔ c < e k)) (l : List α) (k) (chain : (k :: l).IsChain (e · = s ·)) (pairs : (k :: l).Pairwise (e · ≤ s ·))
    (lo : s k ≤ c) (hi : c < e (l.getLastD k)) : (k :: l).find? P = (k :: l).reverse.find? (s · ≤ c) ∧ ((k :: l).find? P).isSome := by
  induction l generalizing k with
  | nil => simp [(hP k lo).2 hi, lo]
  | cons j l ih =>
    rw [List.reverse_cons, List.find?_append]; rw [List.pairwise_cons] at pairs; rw [List.isChain_cons_cons] at chain
    by_cases h : c < e k
    · rw [List.find?_cons_of_pos ((hP k lo).2 h), List.find?_eq_none.2 fun x m => by have := pairs.1 x (List.mem_reverse.1 m); simp; omega]; simp [lo]
    · have := ih j chain.2 pairs.2 (by omega) (by rwa [List.getLastD_cons] at hi)
      rw [List.find?_cons_of_neg (mt (hP k lo).1 h), ← this.1]; exact ⟨(Option.or_of_isSome this.2).symm, this.2⟩
theorem relu2_eq : relu2 = KL.Bf16.square := rfl
theorem roundGate_eq : roundGate = KL.Bf16.blunt := rfl
theorem exp2Bits13_eq : hornerFraction exp2Bits13 = Scan.rising.at := rfl
theorem exp2NegBits14_eq : hornerFraction exp2NegBits14 = Scan.falling.at := rfl
theorem exp2NegBits12_eq : hornerFraction exp2NegBits12 = Scan.asking.at := rfl
theorem decayStep_eq : decayStep = Scan.fading := rfl
theorem sigmoidLut_eq : sigmoidLut = KL.Bf16.logistic := funext fun x => by
  unfold sigmoidLut KL.Bf16.logistic; dsimp only
  rw [show (18 * 2 ^ 13 : ℤ) = 147456 from rfl]; have top := min_le_right ⌊2 ^ 13 * x⌋ 147456; generalize min ⌊2 ^ 13 * x⌋ 147456 = c at top
  by_cases low : c < -720896
  · rw [max_eq_left (by omega), List.find?_eq_none.2 fun k m => by have := (by decide +kernel : ∀ k ∈ sigmoidPieces.reverse, -720896 ≤ k.1) k m; simp; omega]; dsimp only; decide +kernel
  have := last_start (fun k : Knot => k.start) (fun k => k.start + k.width) (fun k => c < k.start + k.width) c (by simp) (knots.drop 2) ⟨-720896, 16384, 19071, 19071, 689069, 175⟩ (by decide +kernel) (by decide +kernel) (not_lt.1 low)
    (top.trans_lt (by decide +kernel))
  rw [max_eq_right (by omega), show knots = ⟨-720897, 1, 0, 0, 0, 0⟩ :: ⟨-720896, 16384, 19071, 19071, 689069, 175⟩ :: knots.drop 2 from rfl, List.find?_cons_of_neg (by simp; omega), this.1,
    show sigmoidPieces = (⟨-720896, 16384, 19071, 19071, 689069, 175⟩ :: knots.drop 2).map fun k => ⟨k.start, k.a, k.b, k.e, k.halvings⟩ from rfl, ← List.map_reverse, List.find?_map]
  generalize List.reverse _ = l
  rw [show (_ ∘ _) = fun k : Knot => decide (k.start ≤ c) from rfl]
  cases List.find? _ l <;> simp [KL.Bf16.Knot.value]
open Scan in
theorem logSoftplus_eq : logSoftplus = softly := funext fun x => by
  unfold logSoftplus softly located; dsimp only
  split_ifs with low high
  · have : ⌊x⌋ < -40 := Int.floor_lt.2 (by exact_mod_cast low)
    rw [min_eq_left (by linarith), List.find?_eq_none.2 fun k m => by have := (by decide +kernel : ∀ k ∈ logSoftplusBins.reverse, -40 ≤ k.2.1) k m; obtain ⟨_, _, _⟩ := k; simp at this ⊢; omega]; dsimp only; decide +kernel
  · rw [min_eq_right high]; decide +kernel
  have a : -40 ≤ ⌊x⌋ := Int.le_floor.2 (by exact_mod_cast not_lt.1 low)
  have b : ⌊x⌋ < 2 ^ 15 := Int.floor_lt.2 (by exact_mod_cast not_le.1 high)
  have := last_start start (fun q => start q + 2 ^ q.2) (fun q => start q ≤ ⌊x⌋ ∧ ⌊x⌋ < start q + 2 ^ q.2) ⌊x⌋ (by simp +contextual) cells.tail (1, 3) (by decide +kernel) (by decide +kernel) a (b.trans_le (by decide +kernel))
  rw [show (1, 3) :: cells.tail = cells by decide +kernel] at this
  rw [min_eq_left (not_le.1 high).le, show logSoftplusBins.reverse = (29, 2 ^ 15, 12) :: cells.reverse.map fun q => (q.1 - 1, start q, q.2) by decide +kernel, List.find?_cons_of_neg (by simpa using b), List.find?_map,
    show (_ ∘ _) = fun q => decide (start q ≤ ⌊x⌋) from rfl, ← this.1]
  obtain ⟨⟨p, e⟩, h⟩ := Option.isSome_iff_exists.1 this.2
  have := (by decide +kernel : ∀ q ∈ cells, q.1 ≠ 0) _ (List.mem_of_find?_eq_some h)
  rw [h]; cases p; exacts [(this rfl).elim, rfl]
end KL.Eval.Bf16
