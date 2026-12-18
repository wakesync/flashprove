-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalBoundsBf16
import KL.EvalBoundsKit
import KL.ReadHybridSame
import KL.ReadScore

/-! Lengths of normalized rows, and what they give for logits. -/

namespace Proofs.Facts
open Finset KL.Eval

theorem last_stream {S : Scheme} (N : Network S) (P : S.Stream → Prop) (first : N.layers = [] → ∀ l t, P (S.embed N.ends l t))
    (each : ∀ layer ∈ N.layers, ∃ a b, layer = a ++ [b] ∧ ∀ X t, P (S.block N.ends b X t).1) (text t) : P (N.streams text N.layers.length t).1 := by
  unfold Network.streams; rw [List.take_length]
  obtain e | ⟨L, layer, e⟩ := N.layers.eq_nil_or_concat
  · rw [e]; exact first e _ t
  obtain ⟨a, b, rfl, h⟩ := each layer (by simp [e])
  simp only [e, List.concat_eq_append, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact h _ t

theorem logits_eq {S : Scheme} (N : Network S) (L text) : (N.run L).logits text = S.logits N.ends (S.finalNorm N.ends (L ≤ N.layers.length)
    (vec (N.streams text N.layers.length).size fun t => (N.streams text N.layers.length t).1) (text.length - 1)).1 := by
  simp only [Network.run, Network.tap, List.getElem?_eq_none le_rfl, Option.bind_none]

theorem wider {n : ℕ} {a b : ℕ → ℤ} {A K ω : ℤ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hω : 0 ≤ ω) (w : n ≤ ω ^ 2) (h : ∀ c, |a c| ≤ |b c| + K)
    (s : ∑ c ∈ range n, b c ^ 2 ≤ A ^ 2) : ∑ c ∈ range n, a c ^ 2 ≤ (A + K * ω) ^ 2 := by
  refine (sum_le_sum fun c _ => sq_le_sq.2 ((h c).trans (le_abs_self _))).trans ?_
  have := KL.Super.Hybrid.sides_scaled (n := n) (x := fun c => |b c|) (y := fun _ => K) (m := 1) (k := 1) (X := A) (Y := K * ω) ⟨by omega, by omega, by positivity⟩
    (by simpa using s) (by simp only [sum_const, card_range, nsmul_eq_mul, one_mul]; nlinarith [sq_nonneg K])
  simpa using this

/-- The inputs of the head, from a row of length 110592 in 14 bits. -/
theorem head_short {D s : ℕ} {V : ℕ → ℤ} {ε L ω : ℤ} (hε : 0 ≤ ε) (hL : Int.sqrt (dot D V V + ε) + 1 ≤ L) (hω : 0 ≤ ω) (w : D ≤ ω ^ 2) :
    ∑ c ∈ range D, ((2 * clampHigh (110592 * 2 ^ s / L * V c / 2 ^ s + 2 ^ 13 + 4) 10 4 - 2 ^ 14 - 7 + 3) / 8) ^ 2 ≤ (ω + 27649) ^ 2 := by
  have p : (0 : ℤ) < 2 ^ s := by positivity
  have q : 0 ≤ dot D V V := sum_nonneg fun _ _ => mul_self_nonneg _
  have r := Int.sqrt_nonneg (dot D V V + ε)
  have l : dot D V V + ε < (Int.sqrt (dot D V V + ε) + 1) ^ 2 := by
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (add_nonneg q hε)
    rw [e, Int.sqrt_natCast]; exact_mod_cast Nat.lt_succ_sqrt' k
  have m0 : 0 ≤ 110592 * 2 ^ s / L := Int.ediv_nonneg (by positivity) (by omega)
  have m1 := pow_le_pow_left₀ (mul_nonneg m0 (by omega)) (Int.ediv_mul_le (110592 * 2 ^ s) (show L ≠ 0 by omega)) 2
  have l2 : dot D V V ≤ L ^ 2 := by nlinarith
  generalize 110592 * 2 ^ s / L = m at *
  have := wider (n := D) (a := fun c => 2 ^ s * (4 * ((2 * clampHigh (m * V c / 2 ^ s + 2 ^ 13 + 4) 10 4 - 2 ^ 14 - 7 + 3) / 8))) (b := fun c => m * V c)
    (A := 110592 * 2 ^ s) (K := 3 * 2 ^ s) (by positivity) (by positivity) hω w (fun c => ?_) ?_
  · simp only [mul_pow, ← mul_sum] at this
    have k : (110592 * 2 ^ s + 3 * 2 ^ s * ω) ^ 2 ≤ (2 ^ s) ^ 2 * (4 ^ 2 * (ω + 27649) ^ 2) := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left (this.trans k) (pow_pos p 2)) (by norm_num)
  · have a := Int.mul_ediv_add_emod (m * V c) (2 ^ s); have b := Int.emod_nonneg (m * V c) p.ne'; have d := Int.emod_lt_of_pos (m * V c) p
    generalize m * V c / 2 ^ s = y at *
    have k : |4 * ((2 * clampHigh (y + 2 ^ 13 + 4) 10 4 - 2 ^ 14 - 7 + 3) / 8)| ≤ |y| + 2 := by
      have := le_abs_self y; have := neg_abs_le y; simp only [clampHigh]; rw [abs_le]; omega
    have e : 2 ^ s * |y| ≤ |m * V c| + 2 ^ s := by
      rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, abs_le]; have := le_abs_self (m * V c); have := neg_abs_le (m * V c); omega
    rw [abs_mul, abs_of_pos p]; nlinarith
  · simp only [mul_pow m, ← mul_sum, sq (V _)]; rw [mul_pow] at m1
    exact (mul_le_mul_of_nonneg_left l2 (sq_nonneg m)).trans m1

/-- The bounds on the ends keep logits apart. -/
theorem apart {vocab width n e head unused scale Λ} (fit : EndsFit vocab width n e head unused scale Λ) {x : ℕ → ℤ}
    (short : 4096 * ∑ c ∈ range n, x c ^ 2 ≤ Λ) {u v} (hu : u < vocab) (hv : v < vocab) (a : unused u) (b : ¬unused v) :
    (scale * dot n x (head u) - if unused u then 2 ^ 31 else 0) / 2 ^ 11 + 2 ^ 15 ≤ (scale * dot n x (head v) - if unused v then 2 ^ 31 else 0) / 2 ^ 11 := by
  obtain ⟨-, -, -, K, k, most, each⟩ := fit
  have p := (each u hu).2.2; have q := (each v hv).2.2
  rw [if_pos a] at p ⊢; rw [if_neg b] at q ⊢
  have z : dot n x (head u) = 0 := sum_eq_zero fun c m => by
    rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ((single_le_sum (f := fun c => head u c ^ 2) (fun _ _ => sq_nonneg _) m).trans p) (sq_nonneg _)), mul_zero]
  have y : |scale * dot n x (head v)| ≤ 2078277632 := abs_le_of_sq_le_sq (by
    have := sum_mul_sq_le_sq_mul_sq (range n) x (head v)
    have s : 0 ≤ ∑ c ∈ range n, x c ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have t := mul_le_mul_of_nonneg_left q s
    have := mul_le_mul_of_nonneg_left (this.trans t) (sq_nonneg scale)
    have := mul_le_mul_of_nonneg_left short (mul_nonneg (sq_nonneg scale) k.1)
    rw [mul_pow, dot]; linarith) (by norm_num)
  rw [z, abs_le] at *; omega

theorem bytes_squares (n) (r : Hybrid.Row) : ∑ k ∈ range (3 * n), r.bytes n k ^ 2 = ∑ i ∈ range 3, ∑ c ∈ range n, (Hybrid.back r).feature KL.Super.streamCode i c ^ 2 := by
  have (K : KL.Super.Code) : ∑ k ∈ range (K.forms.length * n), bytesOf K.forms n (r.code · / 2 ^ K.first) k ^ 2 = ∑ i ∈ range K.forms.length, ∑ c ∈ range n, (Hybrid.back r).feature K i c ^ 2 := by
    simp only [bytesOf, vec_get, Hybrid.onBits_eq]; exact KL.Says.split _ n fun i c => (Hybrid.back r).feature K i c ^ 2
  exact this KL.Super.streamCode

theorem hybrid_short {d : ℕ} (wide : d ∈ Icc 1 8192) {u a s p} (main : (⟨p, 2 ^ u, a, s, 18, 4096⟩ : KL.Super.Cut).main) {ε} (hε : 0 ≤ ε) (V) :
    4096 * ∑ c ∈ range (3 * d), ((Hybrid.streamNorm u a s).rmsNorm d ε V).bytes d c ^ 2 ≤ 2270 ^ 2 * d := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one.2 (mem_Icc.1 wide).1
  letI : KL.Super.Hybrid.Shape := ⟨d, 0, 0, 0, 0, 0, 0, 0, 0, 2 ^ 20, by have := (mem_Icc.1 wide).2; omega⟩
  have k := (KL.Super.Hybrid.row_short main hε V).features
  have e := Hybrid.back_row (Hybrid.streamNorm u a s) (d + 1) ε V p 5
  generalize (Hybrid.streamNorm u a s).rmsNorm (d + 1) ε V = r at *
  replace k : 4096 * ∑ i ∈ range 3, ∑ c ∈ range (d + 1), (Hybrid.back r).feature KL.Super.streamCode i c ^ 2 ≤ (d + 1 : ℕ) * 2270 ^ 2 := by rw [e]; exact k
  rw [mul_comm (2270 ^ 2 : ℤ), bytes_squares]; exact k

theorem bf16_le {x} (h : Bf16.IsBf16 x) : |x| ≤ 2 ^ 128 := by
  obtain ⟨m, z, a, -, b, rfl⟩ := h
  have : (2 : ℚ) ^ z ≤ 2 ^ (120 : ℤ) := zpow_le_zpow_right₀ one_le_two b
  have a : |(m : ℚ)| ≤ 255 := by exact_mod_cast a
  rw [abs_mul, abs_of_pos (a := (2 : ℚ) ^ z) (by positivity)]
  exact (mul_le_mul a this (by positivity) (by norm_num)).trans (by norm_num)

theorem bf16_logit {N : Bf16.RMSNorm} {d B : ℕ} (h : N.InBounds d B) (small : d ≤ B ∧ B ≤ 2 ^ 15) {w : Vec ℚ} (hw : Bf16.InBf16₁ d w) (x) :
    |dotQ d (N.apply d x).normed w| ≤ 2 ^ 271 := by
  obtain ⟨gain, -, dim⟩ := h
  have s : 0 ≤ dotQ d x x := sum_nonneg fun _ _ => mul_self_nonneg _
  have d15 : (d : ℚ) ≤ 2 ^ 15 := by exact_mod_cast small.1.trans small.2
  obtain ⟨n, n0, n15, e⟩ : ∃ n : ℚ, 0 ≤ n ∧ n ≤ 2 ^ 15 ∧ (N.apply d x).normed.get = fun c => x c * KL.Bf16.inverseRoot n (dotQ d x x + N.eps / 2 ^ 64) * N.gain c := by
    cases e : N.dim
    · exact ⟨d, by positivity, d15, by simp only [Bf16.RMSNorm.apply, e, vec_get]; rfl⟩
    rename_i k
    refine ⟨k / 2 ^ 64, by positivity, ?_, by simp only [Bf16.RMSNorm.apply, e, vec_get]; rfl⟩
    have := (mem_Icc.1 (dim k e).2).2.trans (Nat.mul_le_mul_left _ small.2)
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast this.trans_eq (mul_comm ..)
  have r := KL.Bf16.inverseRoot_le n0 (show 0 ≤ dotQ d x x + N.eps / 2 ^ 64 by positivity)
  rw [dotQ, e]; generalize KL.Bf16.inverseRoot .. = ρ at *
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  simp only [mul_assoc (_ * ρ)]
  have a : ∑ c ∈ range d, (x c * ρ) ^ 2 ≤ 2 ^ 15 := by
    simp only [mul_pow, ← sum_mul, sq (x _)]; rw [dotQ] at r s
    have : (0 : ℚ) ≤ ρ ^ 2 * (N.eps / 2 ^ 64) := by positivity
    linarith
  have b : ∑ c ∈ range d, (N.gain c * w c) ^ 2 ≤ 2 ^ 15 * (2 ^ 128 * 2 ^ 128) ^ 2 := by
    refine (sum_le_card_nsmul _ _ ((2 ^ 128 * 2 ^ 128) ^ 2) fun c m => sq_le_sq.2 (le_trans ?_ (le_abs_self _))).trans ?_
    · rw [abs_mul]; exact mul_le_mul (bf16_le (gain c (mem_range.1 m))) (bf16_le (hw c (mem_range.1 m))) (abs_nonneg _) (by positivity)
    rw [card_range, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right d15 (by positivity)
  exact (sum_mul_sq_le_sq_mul_sq ..).trans ((mul_le_mul a b (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by simp only [← pow_add, ← pow_mul]))

theorem noise_le (seed τ t u) : noiseAt seed τ t u ≤ 25552 * τ / 256 := by
  have top : HashCore.Md.guTop / 2 ^ 33 = 817669 := by decide +kernel
  have := HashCore.Md.TG_le (HashCore.Md.noiseSlot (HashCore.Md.hw seed t u))
  rw [noise_eq, KL.Ends.noiseAt_slot]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right τ (show HashCore.Md.TN 10 (HashCore.Md.noiseSlot (HashCore.Md.hw seed t u)) ≤ 25552 by unfold HashCore.Md.TN; omega))

end Proofs.Facts
