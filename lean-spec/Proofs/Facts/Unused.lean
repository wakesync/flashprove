-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Facts.UnusedKit
import Proofs.Goals.EvalStructure

open Statements KL.Eval Finset Proofs.Facts

namespace Proofs.Facts

def Apart (R : Run) : Prop := ¬ R.unused 0 ∧ ∀ text, ∀ u < R.vocab, ∀ v < R.vocab, R.unused u → ¬ R.unused v → R.logits text u + 2 ^ 15 ≤ R.logits text v

theorem transformer_apart {N : Network Transformer.scheme} (h : Transformer.CommitBounds N) (L) : Apart (N.run L) := by
  obtain ⟨some, _, S, s, ⟨head, fit, -⟩, each⟩ := h
  refine ⟨fit.2.2.1, fun text u hu v hv a b => ?_⟩
  have := last_stream N (fun X : Int.Row => ∑ c ∈ range (Int.WeightedEnds.toEnds N.ends).dModel, ((X.x c + 3) / 8) ^ 2 ≤ (S.ω + 27649) ^ 2) (absurd · some) (fun layer m => ?_) text (text.length - 1)
  · have k := apart fit (mul_le_mul_of_nonneg_left this (by norm_num)) hu hv a b
    rw [logits_eq]
    show Int.WeightedEnds.logits N.ends _ u + _ ≤ Int.WeightedEnds.logits N.ends _ v
    unfold Int.WeightedEnds.logits; rw [head]; exact k
  obtain ⟨A, W, B, mlp, router, experts, H, rfl, -, -, -, -, -, -, -, -, ε, g, e, takes⟩ := each layer m
  refine ⟨[_], _, rfl, fun X t => ?_⟩
  show ∑ c ∈ _, (((B.residual.norm.apply _ _).x c + 3) / 8) ^ 2 ≤ _
  rw [e]; exact head_short (s := 37) takes.1.1 le_rfl s.2.1.1.1 s.2.1.2.2.1

theorem general_apart {N : Network General.scheme} (h : General.InBounds N) (L) : Apart (N.run L) := by
  obtain ⟨_, _, _, _, ω, η, -, ⟨roots, fit, first⟩, each⟩ := h
  refine ⟨fit.2.2.1, fun text u hu v hv a b => ?_⟩
  have := last_stream N (fun X : General.Row => ∑ c ∈ range (General.Ends.d_model N.ends), ((X.value c + 3) / 8) ^ 2 ≤ (ω + 27649) ^ 2)
    (fun _ l t => head_short (s := 24) first.1.1 (le_max_left ..) roots.1.1 roots.2.2.1) (fun layer m => ?_) text (text.length - 1)
  · rw [logits_eq]
    refine apart fit (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hu hv a b
    simp only [vec_get]
    refine (sum_le_sum fun c _ => (?_ : _ ≤ _ + if General.Ends.constant N.ends c then (2 : ℤ) ^ 20 else 0)).trans (sum_add_distrib.trans_le (add_le_add this ?_))
    · split_ifs; exacts [le_add_of_nonneg_left (sq_nonneg _), (add_zero _).ge]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    generalize (N.ends : General.Ends) = E
    have : #{c ∈ range E.d_model | E.constant c} ≤ #(Ico (512 * E.bias_block + 480) (512 * E.bias_block + 512)) := card_le_card fun c m => by
      have := of_decide_eq_true (mem_filter.1 m).2; rw [mem_Ico]; omega
    rw [Nat.card_Ico] at this; omega
  obtain ⟨A, M, rfl, -, _, _, -, -, inner⟩ := each layer m
  obtain ⟨-, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, norm⟩ := inner
  exact ⟨[_], _, rfl, fun X t => head_short (s := 39) norm.1.1 (le_max_left ..) roots.1.1 roots.2.2.1⟩

theorem hybrid_apart {N : Network Hybrid.scheme} (h : Hybrid.InBounds N) (L) : Apart (N.run L) := by
  obtain ⟨⟨some, shape⟩, -, ⟨-, fit⟩, each⟩ := h
  refine ⟨fit.2.2.1, fun text u hu v hv a b => ?_⟩
  have wide : Hybrid.Ends.d_model N.ends ∈ Icc 1 8192 := fit.1
  have := last_stream N (fun X : Hybrid.Row => let d := Hybrid.Ends.d_model N.ends; 4096 * ∑ c ∈ range (3 * d), X.bytes d c ^ 2 ≤ 2270 ^ 2 * d) (absurd · some) (fun layer m => ?_) text (text.length - 1)
  · rw [logits_eq]; exact apart fit this hu hv a b
  obtain rfl | ⟨a, b, rfl⟩ := layer.eq_nil_or_concat'
  · have := shape _ m; simp at this; cases this
  refine ⟨a, b, rfl, fun X t => ?_⟩
  have eps : 0 ≤ total 8 b.eps := sum_nonneg fun i l => ((each b (List.mem_flatten.2 ⟨_, m, List.mem_append_right _ (.head _)⟩)).1 i (mem_range.1 l)).1
  have mains := KL.Super.mains
  have pos (p : ℕ) : 0 ≤ 2 ^ p * total 8 b.eps := mul_nonneg (by positivity) eps
  have is : ∃ x ∈ [(45, 25, 37, 54), (31, 24, 29, 42), (33, 29, 35, 44)], ∃ V, (Hybrid.Block.apply b (Hybrid.Ends.d_model N.ends) X t).1 =
      (Hybrid.streamNorm x.1 x.2.1 x.2.2.1).rmsNorm (Hybrid.Ends.d_model N.ends) (2 ^ x.2.2.2 * total 8 b.eps) V := by
    obtain ⟨M | A | E, scale, ε⟩ := b
    · cases h : M.high_precision
      · exact ⟨_, .tail _ (.head _), _, by simp only [Hybrid.Block.apply, h, rows_get, if_false, Bool.false_eq_true]; rfl⟩
      · exact ⟨_, .head _, _, by simp only [Hybrid.Block.apply, h, rows_get, if_true]; rfl⟩
    · exact ⟨_, .tail _ (.head _), _, by simp only [Hybrid.Block.apply, rows_get]; rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), _, by simp only [Hybrid.Block.apply, rows_get]; rfl⟩
  obtain ⟨x, m, V, e⟩ := is
  show 4096 * ∑ c ∈ range _, (Hybrid.Block.apply b (Hybrid.Ends.d_model N.ends) X t).1.bytes _ c ^ 2 ≤ _
  rw [e]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  exacts [hybrid_short wide mains.1 (pos _) V, hybrid_short wide mains.2.1 (pos _) V, hybrid_short wide mains.2.2 (pos _) V]

theorem bf16_apart {N : Network Bf16.scheme} {B most} (h : Bf16.InBounds N B most) (small : B ≤ 2 ^ 15) (L) : Apart (N.run L) := by
  obtain ⟨⟨⟨wide, used⟩, norm, -, head, zero⟩, -⟩ := h
  refine ⟨fun k => (mem_Icc.1 used).1.not_gt (Nat.lt_succ_of_le (of_decide_eq_true k)), fun text u hu v hv a b => ?_⟩
  rw [logits_eq]
  generalize vec _ _ = x
  have k (v) (lt) := abs_le.1 (bf16_logit norm ⟨(mem_Icc.1 wide).2, small⟩ (head v lt) (x (text.length - 1)))
  have q := (k v hv).1
  replace a : Bf16.Ends.used_tokens N.ends ≤ u := of_decide_eq_true a
  replace b : ¬Bf16.Ends.used_tokens N.ends ≤ v := fun z => b (decide_eq_true z)
  show ⌈(2 : ℚ) ^ 10 * (dotQ _ _ _ - if Bf16.Ends.used_tokens N.ends ≤ u then 2 ^ 272 else 0)⌉ + _ ≤ ⌈(2 : ℚ) ^ 10 * (dotQ _ _ _ - if Bf16.Ends.used_tokens N.ends ≤ v then 2 ^ 272 else 0)⌉
  rw [if_pos a, if_neg b]
  have apart (s s' y : ℚ) (p : s = 0) (q : -y ≤ s') (big : 64 ≤ y) : ⌈2 ^ 10 * (s - 2 * y)⌉ + 2 ^ 15 ≤ ⌈2 ^ 10 * (s' - 0)⌉ := by
    have := Int.ceil_lt_add_one (2 ^ 10 * (s - 2 * y)); have := Int.le_ceil (2 ^ 10 * (s' - 0))
    rw [← Int.cast_le (R := ℚ)]; push_cast; linarith
  rw [pow_succ' 2 271]
  exact apart _ _ _ (sum_eq_zero fun c m => by rw [zero u (mem_Ico.2 ⟨a, hu⟩) c (mem_range.1 m), mul_zero]) q ((by norm_num : (64 : ℚ) = 2 ^ 6).trans_le (pow_le_pow_right₀ one_le_two (by omega)))

end Proofs.Facts

theorem Proved.unusedTokensHaveLowLogits : delta% Statements.Goal.unusedTokensHaveLowLogits := by
  intro spec M member committed narrow R
  suffices k : Apart R from ⟨k, noise_le⟩
  obtain N | N | N | N := M <;> obtain ⟨family, m, -, -, h⟩ := member
  · exact transformer_apart (by simpa only [Transformer.InBounds, if_neg (committed N rfl)] using h) _
  exacts [hybrid_apart h _, general_apart h _, bf16_apart h (narrow N rfl family m) _]
