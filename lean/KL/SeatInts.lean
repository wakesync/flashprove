-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatInts.lean: a layer that is read from a class's tensors, against the rules of the family ints. -/
import KL.ReadInts
import KL.SeatTransformerRun
import KL.SchemeTables
import KL.MenuIntsValid
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Says Spec
open Ints (word)
open Says.Menu.Sized (turns routes)
open KL.Sized (Shape Sound)
local notation "Mixer" => StatementLanguage.Attention
abbrev cells : Ints.Cells := Ints.exp16 17 true
@[reducible] local instance dial : Llama.Dial := ⟨some cells⟩
def across (e : ℕ) : ℕ := 2 * (e % 64) + e / 64
theorem across_parts {e} (h : e < 128) : across e % 2 = e / 64 ∧ across e / 2 = e % 64 := by unfold across; omega
theorem across_sum (f : ℕ → ℤ) : ∑ e ∈ range 128, f (across e) = ∑ e ∈ range 128, f e :=
  sum_nbij' across (fun e => 64 * (e % 2) + e / 2) (by simp [across]; omega) (by simp; omega) (fun a h => by have := mem_range.1 h; simp only [across]; omega) (fun a h => by have := mem_range.1 h; simp only [across]; omega) fun _ _ => rfl
theorem across_onto (p : ℕ → Prop) : (∃ e < 128, p (across e)) ↔ ∃ e < 128, p e :=
  ⟨fun ⟨e, h, k⟩ => ⟨_, by unfold across; omega, k⟩, fun ⟨e, h, k⟩ => ⟨64 * (e % 2) + e / 2, by omega, by rwa [show across _ = e by unfold across; omega]⟩⟩
theorem listed_at {α} {n i} {f : ℕ → α} {d} (h : i < n) : (listed n f).getD i d = f i := by simp [listed, h]
variable [R : Reach] [Z : Shape] {S : Shared} {context rows live i : ℕ} {x : Ints.Layer} {N : Says.Ints.Numbers} {o} {E : WeightedEnds} {A : Mixer} {Y : Way}
omit R Z in
theorem framed_flat {D n} {K : Ten.Coding} (h : K.parts.length = 1) (y : List ℕ → ℤ) : (bytesAt D n y).get = flat K D y := by funext k; simp [bytesAt, flat, Says.Ints.columns, h]
theorem framed_norm {shift j} (h : shift = if j = 0 then 24 else 37) : NormIs false (outerNorm shift (word x "words/outer_eps") (word x "words/gain")) (Says.worded (KL.Sized.outer j) x .finest) := by
  subst h; cases j <;> exact ⟨rfl, by norm_num [outerNorm, Says.worded, KL.Sized.outer, Llama.outer], rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
theorem framed_attn (hN : N.layer i = Menu.Sized.layer live x o) (code : o.coding = .finest) (sizes : S.kvHeads = Z.h + 1 ∧ S.ratio = Z.g + 1) {D} (wide : E.dModel = D) (long : context ≤ 1024 ↔ ¬R.long)
    {q} (mix : A = { Menu.Sized.mixer (turns x) with position := if turns x then .table false 1 q else .none, queryFactor := A.queryFactor, mask := A.mask })
    (table : turns x → ∀ t < rows, ∀ T, ∀ p < 64, (S.rope context).angles E.nearestAngles T p t = (N.cos 0 0 (Y.turn t) p, N.sin 0 0 (Y.turn t) p)) :
    let B := attentionOf S context x; (∀ t < rows, (B.temperature.elim (1, 0) fun T => (T.at t, 11)) = Y.late t) → (∀ t, (B.mask.elim 0 fun n => t - t % n) = Y.start t) →
    (∀ t < rows, (B.softmax.blockwise.filter fun B => B.chunk ≤ t ∧ B.block ≤ t - Y.start t).isSome = Y.several t) →
    (∀ C ∈ B.softmax.blockwise, ∀ t, Y.several t → C.block = Y.block ∧ 2 ^ (B.softmax.curve.shift + 1) = Y.step ∧ (C.rescaleFactors.getD · 0) = Y.share ∧ C.rescaleBits + C.guardBits = Y.more) →
    AttnIs false rows B (projectionsOf S D x) E A N i Y (Z.g + 1) across := by
  intro B late start several joined
  have pos : A.position = if turns x then .table false 1 q else .none := by rw [mix]
  have pair {e} (h : e < 128) : (if turns x then (Says.Ints.paired A.position (across e)).1 else (Says.Ints.paired A.position (across e)).1 / 2) = e % 64 := by
    rw [pos]; cases turns x <;> simp [Says.Ints.paired, across_parts h]
  have one : o.coding.parts.length = 1 := by rw [code]; rfl
  refine ⟨by rw [mix]; simp [B, attentionOf, sizes, Menu.Sized.mixer, Says.Ints.forties], fun n => by rw [mix]; simp [Says.Ints.group, Menu.Sized.mixer, Says.Ints.forties, StatementLanguage.Grouping.group],
    by rw [mix, hN]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, across_sum, across_onto, fun t lt T h n y y' k e he => ?_, fun n hn => ?_, fun n hn e he => ?_, ?_, ?_, late, start, several, joined⟩
  · have p := across_parts he; have z := parts h e he
    by_cases u : turns x; swap
    · simp only [B, attentionOf, if_neg (of_decide_eq_false (Bool.eq_false_iff.2 u)), Option.map_none, rotate, Option.elim, Says.Ints.turned, pos, u, Bool.false_eq_true, if_false, if_true, k e he]
    simp only [B, attentionOf, if_pos (of_decide_eq_true u), Option.map_some, rotate, Option.elim, Says.Ints.turned, pos, u, if_true, reduceCtorEq, if_false, z, table u t lt T _ (Nat.mod_lt e (by omega)), k e he,
      Says.Ints.paired, Says.Ints.tableOf, Nat.mod_one, p, Bool.false_eq_true, decide_eq_true_eq]
    by_cases c : e < 64
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), add_assoc (128 * h), k _ (by omega), show across (e + 64) = across e + 1 by unfold across; omega]
    · rw [if_neg c, if_pos (by omega), if_neg (by omega), show 128 * h + e - 64 = 128 * h + (e - 64) by omega, k _ (by omega), show across (e - 64) = across e - 1 by unfold across; omega]
  · have m : n < (Z.h + 1) * (Z.g + 1) := by simpa only [B, attentionOf, sizes] using hn
    have a := among_parts m
    simp only [B, attentionOf, projectionsOf, sizes, hN, Menu.Sized.layer, listed_at m, a, if_true, wide, true_and]
    intro e he; simp only [querySpot, sizes, parts n e he, across_parts he, pair he, listed_at (Nat.mod_lt e (by omega : 0 < 64)), framed_flat one, and_self, implies_true]
  · replace hn : n < Z.h + 1 := by simpa only [B, attentionOf, sizes] using hn
    simp only [B, attentionOf, projectionsOf, sizes, hN, Menu.Sized.layer, listed_at hn, if_true, wide, keySpot, parts n e he, across_parts he, pair he, listed_at (Nat.mod_lt e (by omega : 0 < 64)), framed_flat one, List.append_nil, and_self]
  · rw [hN]; refine ⟨⟨rfl, rfl, rfl, ?_⟩, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.add_pos_left (by decide) _⟩
    show (if _ then 40 else 43) = 40 + Reach.more; unfold Reach.more; revert long; cases R.long <;> simp +contextual
  · rw [hN]; exact ⟨rfl, rfl, funext fun y => (ExpTable.at_cells (C := Ints.exp16 17) rfl y).trans rfl, rfl⟩
omit R Z in
theorem framed_mlp {D half under groups e} (k : ∀ g < groups, 1 + x ("words/" ++ half ++ "times") [g] ∣ 96) : MlpIs .fine D (mlpOf x half groups) (linesOf D x half (under e) groups) (Llama.lines x half under) (Llama.neurons groups) e := by
  refine ⟨mul_comm .., ⟨rfl, Nat.succ_pos _⟩, fun n hn => ?_, fun n _ => ⟨?_, ?_, fun _ => rfl⟩⟩
  · replace hn : n / 128 < groups := Nat.div_lt_of_lt_mul hn
    simp only [mlpOf, listed_at hn, Activation.at, piecewise_eq (l := fixedSteps) rfl]; refine ⟨rfl, fun y => ?_⟩
    have c (f) (hf : f < 3) (j) (hj : j < 43) : ((listed 3 fun j => listed 43 (x ("words/" ++ half ++ "silu") [n / 128, j, ·])).getD f []).getD j 0 = x ("words/" ++ half ++ "silu") [n / 128, f, j] := by rw [listed_at hf, listed_at hj]
    have d : 96 / (1 + x ("words/" ++ half ++ "times") [n / 128]) * y = 96 * y / (1 + x ("words/" ++ half ++ "times") [n / 128]) := by rw [mul_comm 96, Int.mul_ediv_assoc _ (k _ hn), mul_comm]
    have s (f) (hf : f < 3) (p : ℕ → ℤ) := sum_congr (s₁ := range 42) rfl fun j m => congrArg (· * p j) (c f hf (j + 1) (Nat.succ_lt_succ (mem_range.1 m)))
    simp only [d, c _ (show 0 < 3 by omega) 0, c _ (show 1 < 3 by omega) 0, c _ (show 2 < 3 by omega) 0, s 0, s 1, s 2, Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_add_one]; rfl
  all_goals simp only [linesOf, framed_flat (K := .fine) rfl, List.append_assoc]; rfl
theorem framed_feed {m D} (hN : N.layer i = Menu.Sized.layer live x o) (F : Sound m x) (sizes : routes x → (S.experts = 8 * live ∧ 0 < live ∧ S.expertGroups = Z.r + 1)) :
    FeedIs D (feedOf S x (Z.n + 1)) (linesOf D x "" [] (Z.n + 1)) ⟨S.experts, fun e => ⟨D, (x "router" [place S e, ·])⟩⟩ ⟨S.experts, fun e => linesOf D x "routed_" [place S e] S.expertGroups⟩
      (N.layer i) (Llama.neurons (Z.n + 1)) (if routes x then some (Menu.Sized.shared live) else none) := by
  rw [hN]; refine ⟨rfl, rfl, ⟨framed_mlp (under := fun _ => []) fun g hg => (F.parts (.inl ⟨rfl, rfl, rfl⟩) g (by omega)).1.1, rfl⟩, by unfold feedOf routes; split <;> simp [*], fun C hC e he => ?_⟩
  by_cases u : routes x; swap; · simp [u] at he
  obtain ⟨a, b, c⟩ := sizes u; have u' := of_decide_eq_true u
  simp only [feedOf, u, u', if_true, Option.mem_def, Option.some.injEq] at hC he; subst hC he
  have p (j) : place S j = Menu.placed live j := by rw [place, a, Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨⟨a, by show 0 < S.experts; omega, rfl⟩, ⟨funext fun y => curve_eq (SigmoidTable.sigmoid11 32).curve.1 (SigmoidTable.sigmoid11 32).curve.2 y, rfl, rfl⟩, fun j _ => ⟨by simp only [p]; rfl, ?_⟩⟩
  simp only [p, c]; exact framed_mlp (under := ([Menu.placed live ·])) fun g hg => (F.parts (.inr ⟨u', rfl, rfl, 0, by omega, F.alive u', rfl⟩) g (by omega)).1.1
end KL.Eval.Transformer
