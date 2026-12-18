-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberIntsLayer.lean: a layer in the format of the family ints is read in bounds. -/
import KL.MemberIntsKit
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Allow.DenseEq
open Ints (Layer word)
open Spec (Tensors Reach)
open Conditions (innerOver NeuronsInRange SmallCoefficients IsSingle live)
open Conditions.Dense (LayerInRange AttentionFits NeuronsFit)
variable {x : Layer} {D G R : ℕ} {half : String} {front under : List ℕ}
def helpersOf (K : ℕ) (x : Layer) : Helpers := let y k := x k [0]; ⟨y "words/cap", y "words/inner_cap", y "words/often", y "words/root", y "words/peak", y "words/middle", y "words/end",
  fun h => x "words/q_reach" [h / K, h % K], fun h => x "words/q_length" [h / K, h % K], (x "words/k_reach" [·]), (x "words/k_length" [·]), (x "words/curve" [·]), (x "words/routed_curve" [·])⟩
theorem byte_lt {n k : ℕ} (h : k < n * D) (d : D ≤ 8192) : k / D < n ∧ k % D < 8192 :=
  ⟨Nat.div_lt_of_lt_mul (mul_comm n D ▸ h), (Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => by simp [z] at h)).trans_le d⟩
theorem bytes_inner {K n} {y : List ℕ → ℤ} {u} : innerOver K D y u u = gaugedInner (Conditions.gaugeOf K).1 D (bytesAt D n fun l => y (u ++ l)) (bytesAt D n fun l => y (u ++ l)) :=
  inner_eq fun j _ c h => by simp only [bytesAt, split_at D j h, and_self]
theorem mlp_fits (r : NeuronsInRange x half front R) (le : G ≤ R) (h : ∀ g < G, SmallCoefficients x half g ∧ Conditions.ActivationFits x half g) : (mlpOf x half G).Fits (x ("words/" ++ half ++ "curve") [·]) := by
  have e : (mlpOf x half G).hidden / 128 = G := Nat.mul_div_cancel_left _ (by decide)
  refine ⟨⟨⟨G, rfl⟩, (listed_length ..).trans e.symm, (listed_length ..).trans e.symm, nofun⟩, (x ("words/" ++ half ++ "silu") [·, ·, ·]), by rw [e]; rfl, fun g m => ?_⟩
  rw [e] at m; have lt := m.trans_le le; obtain ⟨-, -, s, η, u⟩ := r
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons, Conditions.Unsigned, Conditions.HasBits, ev_cons, ev_nil] at s η u
  obtain ⟨⟨a, b, c⟩, k⟩ := (bent_iff fun _ _ _ _ => rfl).1 (h g m).2
  dsimp only at a b c k; have t := u.1 g lt; have p := u.2.2.1 g lt
  simp only [mlpOf, listed_get _ m]
  rw [← a, Int.mul_ediv_cancel _ (by omega)]
  exact ⟨u.2.1 g lt, activation_iff.2 ⟨⟨fun j y => ⟨s g lt j y, (h g m).1 j y⟩, p.1.lt_of_ne fun z => by simp [← z] at a, b, ⟨_, a.symm⟩, (u.2.2.2.2.2.1 g lt).1, c⟩, _, _, _, ⟨η g lt, u.2.2.2.1 g lt, u.2.2.2.2.1 g lt⟩, k⟩⟩
theorem mlp_short {κ} (r : NeuronsInRange x half front R) (le : G ≤ R) (d : D ≤ 8192) (f : List.Forall₂ (· < ·) under front)
    (h : ∀ g < G, ∀ name ∈ ["gate", "up"], ∀ j < 128, innerOver .fine D (x (half ++ name)) (under ++ [g] ++ [j]) (under ++ [g] ++ [j]) ≤ κ) : (mlpOf x half G).Short (linesOf D x half under G) D κ := by
  have k name (m : name ∈ ["gate", "up"]) : let X : Mat ℤ := ⟨128 * G, fun n => bytesAt D 2 fun l => x (half ++ name) (under ++ [n / 128] ++ [n % 128] ++ l)⟩
      (Format.int 8).Holds (128 * G) (2 * D) X ∧ ∀ n < 128 * G, gaugedInner gaugeOfTwo D (X n) (X n) ≤ κ :=
    ⟨fun n a c b => r.1 name m _ (by have := byte_lt b d; simp only [List.append_assoc]; exact List.rel_append f (by simp; omega)), fun n a => (bytes_inner (K := .fine)).ge.trans (h _ (by omega) name m _ (by omega))⟩
  exact ⟨fun c a n (b : n < 128 * G) => r.2.1 _ (List.rel_append f (by simp; omega)), List.forall_mem_cons.2 ⟨k _ (.head _), List.forall_mem_singleton.2 (k _ (.tail _ (.head _)))⟩⟩
theorem norm_takes {e b c ℓ} (s : ∀ y ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56)], IsSingle x y.1 y.2) (h : Conditions.NormTakes x e b c ℓ) : NormTakes (word x "words/outer_eps") (word x "words/gain") e b c ℓ := by
  simp only [List.forall_mem_cons] at s
  rw [show word x "words/outer_eps" = _ from single_word s.1, show word x "words/gain" = _ from single_word s.2.1]
  exact ⟨s.1.1, s.2.1.1, h.1, _, ⟨s.2.2.1.1.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩
theorem words_of (r : LayerInRange x) : ∀ k ∈ ["words/turns", "words/boost", "words/weight", "words/keep", "words/inner_eps"], word x k = x k [0] := by
  have s := r.1; simp only [List.forall_mem_cons] at s ⊢
  exact ⟨single_word s.1, single_word s.2.1, single_word s.2.2.1, single_word s.2.2.2.1, single_word s.2.2.2.2.1, nofun⟩
variable {v : Tensors} {i : ℕ} {E : Ends}
theorem lives (v : Tensors) : live (v 0 "mask/head0*") 32 = (sharedOf v).kvHeads ∧ live (v 0 "mask/query*") 16 = (sharedOf v).ratio ∧ live (v 0 "mask/d0*") 8192 = Menu.width v :=
  have _ := Reach.short; ⟨live_is Sized.headMask v, live_is Sized.queryMask v, live_is Menu.wide v⟩
theorem attention_fits {d} (e : E.dModel = Menu.width v) (r : LayerInRange (v i)) (h : AttentionFits (Ints.exp16 17 d) (1024 < E.context) v i)
    (hot : 8192 < E.context → word (v i) "words/turns" = 0 → ∀ g < (sharedOf v).ratio, ∀ j < (sharedOf v).kvHeads, (∀ c < 64, v i "words/q" [g, j, c] * 2764 * 7900001 < 32638 * 2 ^ 35) ∧ v i "words/q_reach" [g, j] * 2764 < (v i "words/q_length" [g, j] - 10) * 2 ^ 35) :
    let S := sharedOf v; (attentionOf S E.context (v i)).Fits (projectionsOf S E.dModel (v i)) (helpersOf S.kvHeads (v i)) S E := by
  intro S; have wd := words_of r; obtain ⟨s, m, u⟩ := r; have l := lives v
  have a : S.kvHeads ≤ 32 := l.1 ▸ count_le ..; have b : S.ratio ≤ 16 := l.2.1 ▸ count_le ..; have c : E.dModel ≤ 8192 := e ▸ l.2.2 ▸ count_le ..
  simp only [AttentionFits, l, ← e, table_eq, table_end] at h
  have ρ : v 0 "model/half_root" [0] = S.ρ ∧ v 0 "model/turn" [0] = S.τ := ⟨rfl, rfl⟩; rw [ρ.1, ρ.2] at h
  change ∀ _ _, ∀ g < S.ratio, ∀ j < S.kvHeads, _ at hot; rw [show sharedOf v = S from rfl] at h; clear ρ l e; clear_value S; generalize v i = x at *
  simp only [List.forall_mem_cons, IsSingle, Conditions.Unsigned, Conditions.HasBits, ev_cons, ev_nil, String.reduceAppend] at s m u wd h
  have q {n} (p : n < S.kvHeads * S.ratio) : n / S.kvHeads < S.ratio ∧ n % S.kvHeads < S.kvHeads := ⟨Nat.div_lt_of_lt_mul p, Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => by simp [z] at p)⟩
  have q' {n} (p : n < 128 * (S.kvHeads * S.ratio)) := q (n := n / 128) (by omega)
  have sp (n) {p c : ℕ} (y : p < 2) (z : c < 64) : (128 * n + (64 * p + c)) / 128 = n ∧ (128 * n + (64 * p + c)) % 128 / 64 = p ∧ (128 * n + (64 * p + c)) % 64 = c := by omega
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  simp only [Attention.Fits, attentionOf, List.forall_mem_cons, wd]
  refine ⟨⟨⟨fun n y k z => ?_, fun n y k z => ?_, fun n y k z => ?_, nofun⟩, fun k z n y => ?_, fun n y => ?_, s.2.1.1, s.2.2.1.1, s.2.2.2.2.1.1, s.2.2.2.2.2.2.2.2.2.1.1, s.2.2.2.2.2.2.2.2.2.2.2.1.1, s.2.2.2.2.2.1.1, ⟨s.2.2.2.2.2.2.1.1.1, h4⟩, nofun⟩,
    ⟨h1, h2, by revert h3; split <;> exact id⟩, ⟨fun j y => ?_, fun n y => (bytes_inner (K := .finest)).ge.trans ((h _ (by omega)).2.2.1 _ (by omega) _ (by omega))⟩, fun n y => ?_⟩
  · have := q' y; have := byte_lt z c; apply m.1 <;> omega
  · have := byte_lt z c; apply m.2.1 <;> omega
  · have := byte_lt z c; apply m.2.2.1 <;> omega
  · have := q' y; apply m.2.2.2.1 <;> omega
  · have k := (h (n / 128) (by omega)).2.1; exact ⟨k.1 _ (by omega) _ (by omega), k.2.1 _ (by omega) _ (by omega)⟩
  · have t (c) (z : c < 64) : ((listed S.kvHeads fun h => listed 64 (x "words/k" [h, ·])).getD j []).getD c 0 = x "words/k" [j, c] := by rw [listed_get _ y, listed_get _ z]
    refine (head_iff (x := x) (key := "k") (head := [j]) (fun p y c z => ⟨?_, fun k _ d o => ?_⟩) (fun c z => (t c z).symm) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩).2
      ⟨⟨u.2.2.2.2.1 j (by omega), u.2.2.2.2.2.2.1 j (by omega), fun c z => t c z ▸ u.2.1 j (by omega) c z⟩, (h j y).1⟩ <;> simp only [projectionsOf, bytesAt, keySpot, sp j y z]
    exacts [rfl, by rw [(split_at _ k o).1, (split_at _ k o).2]; rfl]
  have t (c) (z : c < 64) : ((listed (S.kvHeads * S.ratio) fun h => listed 64 (x "words/q" [h / S.kvHeads, h % S.kvHeads, ·])).getD n []).getD c 0 = x "words/q" [n / S.kvHeads, n % S.kvHeads, c] := by rw [listed_get _ y, listed_get _ z]
  have p := q y; obtain ⟨k1, k2, k3, k4⟩ := (h _ p.2).2.2.2 _ p.1; have o := u.2.2.1 _ (p.1.trans_le b) _ (p.2.trans_le a)
  rw [listed_get 0 y]
  refine ⟨⟨(head_iff (x := x) (key := "q") (head := [n / S.kvHeads, n % S.kvHeads]) (fun p y c z => ⟨rfl, fun k _ d o => ?_⟩) (fun c z => (t c z).symm) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩).2
      ⟨⟨u.2.2.2.1 _ (by omega) _ (by omega), u.2.2.2.2.2.1 _ (by omega) _ (by omega), fun c z => t c z ▸ u.1 _ (by omega) _ (by omega) c z⟩, k1⟩, k2, o, ?_⟩, fun far still => ?_⟩
  · simp only [projectionsOf, bytesAt, querySpot, sp n y z, split_at _ k o]; rfl
  · by_cases z : E.context ≤ 1024 <;> simp only [rowsFor, z, if_true, if_false, Conditions.extraBits, ← not_le, not_true, not_false_iff, decide_true, decide_false, Bool.false_eq_true] at k3 k4 ⊢
    exacts [⟨by simpa using o.1, k3⟩, ⟨k4 trivial, k3⟩]
  · have z : x "words/turns" [0] = 0 := by have := s.1.1; split at still; exacts [(nomatch still), by omega]
    have k := hot far (wd.1.trans z) _ p.1 _ p.2
    exact ⟨k.2, fun c z => t c z ▸ k.1 c z⟩
theorem lengths_fit (ω : 0 ≤ v 0 "model/wide" [0]) (s : ∀ y ∈ [("outer_eps", 90), ("gain", 44), ("longest", 56)], IsSingle (v i) y.1 y.2) (r : LayerInRange (v i)) (t : NeuronsInRange (v i) "routed_" front R) (le : (sharedOf v).expertGroups ≤ R)
    (h : Conditions.Dense.LengthsFit v i (range G) (range (sharedOf v).expertGroups)) {c} : let S := sharedOf v; LengthsFit (attentionOf S c (v i)) (feedOf S (v i) G) (helpersOf S.kvHeads (v i)) S.ω := by
  intro S; have wd := words_of r; replace r := r.1; replace t := t.2.2.2.2
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons, Conditions.Unsigned, ev_cons, ev_nil, String.reduceAppend] at t wd r
  have p (half n) (y : ℕ → ℤ) : ∑ g ∈ range ((mlpOf (v i) half n).hidden / 128), (mlpOf (v i) half n).downScale.getD g 0 * y g = ∑ g ∈ range n, v i ("words/" ++ half ++ "counts") [g] * y g := by
    rw [show (mlpOf (v i) half n).hidden / 128 = n from Nat.mul_div_cancel_left _ (by decide)]; exact sum_congr rfl fun g m => congrArg (· * _) (listed_get _ (mem_range.1 m))
  have a : 0 ≤ ∑ g ∈ range S.expertGroups, v i "words/routed_counts" [g] * 1 := sum_nonneg fun g m => mul_nonneg (t.2.1 g ((mem_range.1 m).trans_le le)).1 zero_le_one
  have b : 0 ≤ ∑ g ∈ range S.expertGroups, v i "words/routed_counts" [g] * (v i "words/routed_curve" [g] * 7900000 + 2 ^ 22) := sum_nonneg fun g m =>
    mul_nonneg (t.2.1 g ((mem_range.1 m).trans_le le)).1 (by have := (t.2.2.2.2.2.1 g ((mem_range.1 m).trans_le le)).1; omega)
  replace b := mul_nonneg ω b
  simp only [Conditions.Dense.LengthsFit, lives v] at h; obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have m : (128 * (S.kvHeads * S.ratio : ℕ) : ℤ) = 128 * S.ratio * S.kvHeads := by push_cast; ring
  simp only [LengthsFit, attentionOf, feedOf, wd, m]
  refine ⟨⟨r.2.2.2.1.1, r.2.2.2.2.2.2.2.1.1, r.2.2.2.2.2.2.2.2.1.1⟩, ?_, h2, ?_, h4, _, _, rfl, norm_takes s h5⟩ <;> split <;> simp only [Option.elim, p]
  exacts [h1, le_trans (by simp only [String.reduceAppend, S]; linarith) h1, h3, le_trans (by simp only [String.reduceAppend, helpersOf, S, sharedOf, mul_add] at b ⊢; linarith) h3]
end KL.Eval.Transformer
