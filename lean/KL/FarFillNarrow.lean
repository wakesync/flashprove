-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarFillNarrow.lean: narrow layers exist, and a layer reads weights and rows inside their axes alone. -/
import KL.FarFillAttend
import KL.Bf16Route
set_option exponentiation.threshold 900
namespace KL.Far
open Finset Function Spec Nemotron Bf16
variable {P : Setting} {Z : Frame} {B : Seats} {i n : ℕ} {w w' : Bf16.Layer} {x x' : ℕ → ℕ → ℚ}

/-- No head hears a source, and q = k = 0. -/
def Quiet (w : Bf16.Layer) : Prop := ∀ key ∈ ["heard", "q", "k"], ∀ l, w key l = 0
theorem Quiet.source (h : Quiet w) (g a) : source Z w g a = 0 := by simp [Far.source, h "heard"]
theorem Quiet.narrow (h : Quiet w) (chunk x band offset n) : Narrow Z chunk w x band offset n := by
  have z : nearest 0 = 0 := by norm_num [nearest, largest]
  refine ⟨0, 1, fun _ _ => ⟨by simp, le_rfl, fun _ _ => ?_⟩, fun _ _ _ _ => ⟨?_, by simp [h.source]⟩⟩ <;> norm_num [extent, cap, query, key, turned, Bf16.line, h "q", h "k", z]
variable (ok : P.ok Z B) (h : ∀ q ∈ shapes Z i, ∀ e, Ok e → w q.1 (vals e q.2) = w' q.1 (vals e q.2))
include h
theorem agree₂ (key) (u v : Var) {a b} (ha : a ≤ u.top) (hb : b ≤ v.top) (m : (key, each [u, v]) ∈ shapes Z i := by simp [shapes, Bf16.shapes, farShapes, *]) (ne : u.name ≠ v.name := by simp) : w key [a, b] = w' key [a, b] := by
  simpa [update_other ne] using h _ m _ ((ok_zero.update ha).update hb)
theorem normed_congr {y y' : ℕ → ℚ} (hy : ∀ d < Z.width, y d = y' d) {k g} (m : (k, each [number, piece]) ∈ shapes Z i ∧ (g, each [Z.d]) ∈ shapes Z i) : ∀ d < Z.width, normed Z (w k) (w g) y d = normed Z (w' k) (w' g) y' d := fun d hd => by
  have s (a) (ha : a ≤ 1) : ∑ j ∈ range 4, w k [a, j] = ∑ j ∈ range 4, w' k [a, j] := sum_congr rfl fun j l => agree₂ h k number piece ha (Nat.le_of_lt_succ (mem_range.1 l)) m.1
  rw [normed, normed, factor, factor, s 0 zero_le_one, s 1 le_rfl, sum_congr (s₁ := range Z.width) rfl fun d l => by rw [hy d (mem_range.1 l)], hy d hd]
  exact congrArg _ (by simpa using h _ m.2 _ (ok_zero.update (v := Z.d) (Nat.le_sub_one_of_lt hd)))
include ok
theorem finished_congr {y y' : ℕ → ℚ} (hy : ∀ d < Z.width, y d = y' d) : ∀ d < Z.width, finished Z w y i d = finished Z w' y' i d := fun d hd => by
  have s := normed_congr h hy (k := "numbers2") (g := "gain2") (by simp [shapes, Bf16.shapes])
  have ln {key} {v : Var} {a} (ha : a ≤ v.top) (m : (key, each [v, Z.d]) ∈ shapes Z i) (ne : v.name ≠ 6) : line Z.width (second Z w y) (w key) [a] = line Z.width (second Z w' y') (w' key) [a] :=
    sum_congr rfl fun d l => congrArg₂ _ (s d (mem_range.1 l)) (agree₂ h key v Z.d ha (Nat.le_sub_one_of_lt (mem_range.1 l)) m ne)
  have down {v : Var} {n} (top : v.top = n - 1) (m : ∀ q ∈ [("gate", each [v, Z.d]), ("up", each [v, Z.d]), ("down", each [Z.d, v])], q ∈ shapes Z i) (ne : v.name ≠ 6) : line n (neuron Z w y) (w "down") [d] = line n (neuron Z w' y') (w' "down") [d] :=
    sum_congr rfl fun a l => have ha : a ≤ v.top := top ▸ Nat.le_sub_one_of_lt (mem_range.1 l)
      congrArg₂ _ (by rw [neuron, neuron, ln ha (m _ (by simp)) ne, ln ha (m _ (by simp)) ne]) (agree₂ h _ Z.d v (Nat.le_sub_one_of_lt hd) ha (m _ (by simp)) ne.symm)
  unfold finished; split_ifs with k; swap
  · rw [gatedOnly, gatedOnly, hy d hd, down (v := Z.wide i) rfl (by simp [shapes, Bf16.shapes, k]) (by simp)]
  have lg (e) (he : e < Z.experts) : logit Z w y e = logit Z w' y' e := ln (v := Z.expert) (Nat.le_sub_one_of_lt he) (by simp [shapes, Bf16.shapes, k]) (by simp)
  have c : chosen Z w y = chosen Z w' y' := by
    have a := chosen_is (w := w) (X := y) ok.1.2.2.2.2.2.2.2.1; have b := chosen_is (w := w') (X := y') ok.1.2.2.2.2.2.2.2.1
    refine le_antisymm (not_lt.1 fun c => (a.2.2 _ c).not_ge ?_) (not_lt.1 fun c => (b.2.2 _ c).not_ge ?_)
    exacts [by rw [lg _ a.1, lg _ b.1]; exact b.2.1 _ a.1, by rw [← lg _ a.1, ← lg _ b.1]; exact a.2.1 _ b.1]
  have lt := (chosen_is (w := w') (X := y') ok.1.2.2.2.2.2.2.2.1).1
  have o {a b} (ha : a < Z.width) (hb : b < Z.neurons) := ((ok_zero.update (v := Z.expert) (Nat.le_sub_one_of_lt lt)).update (v := Z.d) (Nat.le_sub_one_of_lt ha)).update (v := Z.neuron) (Nat.le_sub_one_of_lt hb)
  have r (key) {a} (ha : a < Z.neurons) (m : (key, each [Z.expert, Z.d, Z.neuron]) ∈ shapes Z i) : routedSum Z w y key a = routedSum Z w' y' key a := sum_congr rfl fun d l =>
    congrArg₂ _ (congrArg₂ _ (s d (mem_range.1 l)) (by rw [share, share, c, lg _ lt, agree₂ h "dense" number piece (Nat.zero_le _) (Nat.zero_le _)])) (by simpa [c] using h _ m _ (o (mem_range.1 l) ha))
  rw [added, added, hy d hd, down (v := Z.neuron) rfl (by simp [shapes, Bf16.shapes, k]) (by simp), sum_congr rfl fun a l => by
    rw [routed, r _ (mem_range.1 l) (by simp [shapes, Bf16.shapes, k]), r _ (mem_range.1 l) (by simp [shapes, Bf16.shapes, k]), c,
      show w "routed_down" [_, a, d] = w' "routed_down" [chosen Z w' y', a, d] by simpa using h ("routed_down", each [Z.expert, Z.neuron, Z.d]) (by simp [shapes, Bf16.shapes, k]) _ (o hd (mem_range.1 l))]]
  rfl
theorem heads_congr (hx : ∀ t < n, ∀ d < Z.width, x t d = x' t d) : (∀ t < n, ∀ d < Z.width, middle Z B.rows w x t d = middle Z B.rows w' x' t d) ∧ ∀ band offset, Narrow Z B.rows w' x' band offset n → Narrow Z B.rows w x band offset n := by
  have o {e c} (he : Ok e) (hc : c < 128) := (he.update (v := pair) (i := c / 2) (by simp; omega)).update (v := side) (i := c % 2) (by simp; omega)
  have ln (key) (v : Var) {t g} (ht : t < n) (hg : g ≤ v.top) (m : (key, channel v ++ each [Z.d]) ∈ shapes Z i) (ne : v.name = 7 ∨ v.name = 13) (c) (hc : c < 128) : line Z.width (input Z w x t) (w key) [g, c] = line Z.width (input Z w' x' t) (w' key) [g, c] :=
    sum_congr rfl fun d l => congrArg₂ _ (normed_congr h (hx t ht) (by simp [shapes, Bf16.shapes]) d (mem_range.1 l)) (by
      rcases ne with ne | ne <;> simpa [channel, ne, Nat.div_add_mod] using h _ m _ (o ((ok_zero.update hg).update (v := Z.d) (Nat.le_sub_one_of_lt (mem_range.1 l))) hc))
  have tn (key t) {a a' : ℕ → ℚ} (ha : ∀ c < 128, a c = a' c) (m : (key, each [Z.turn, pair, trig, half]) ∈ shapes Z i) {c} (hc : c < 128) : turned (w key) (t % B.rows) a c = turned (w' key) (t % B.rows) a' c := by
    have u (k j) (hk : k ≤ 1) (hj : j ≤ 1) : w key [t % B.rows, c / 2, k, j] = w' key [t % B.rows, c / 2, k, j] := by
      simpa using h _ m _ (((o (ok_zero.update (v := Z.turn) (Nat.le_sub_one_of_lt ((Nat.mod_lt t ok.2.1.rows_pos).trans_eq ok.2.2.1.symm))) hc).update (v := trig) hk).update (v := half) hj)
    simp only [turned, u _ _ zero_le_one zero_le_one, u _ _ zero_le_one le_rfl, u _ _ le_rfl zero_le_one, u _ _ le_rfl le_rfl, ha c hc, ha (c - 1) (by omega)]
    split_ifs; exacts [by rw [ha _ (by omega)], rfl]
  have q {t g} (ht : t < n) (hg : g < Z.heads) (c) (hc : c ∈ range 128) : query Z B.rows w x t g c = query Z B.rows w' x' t g c := by
    have u (j) (hj : j ≤ 1) := agree₂ h "heat" warmth portion (a := min ((t + 1) / B.rows) 16) (by simp) hj
    rw [query, query, heat, u 0 zero_le_one, u 1 le_rfl, tn _ _ (ln "q" Z.head ht (Nat.le_sub_one_of_lt hg) (by simp [shapes, Bf16.shapes]) (.inl rfl)) (by simp [shapes, Bf16.shapes]) (mem_range.1 hc)]; rfl
  have k {t g} (ht : t < n) (hg : g < Z.sources) (c) (hc : c ∈ range 128) : key Z B.rows w x t g c = key Z B.rows w' x' t g c := by
    rw [key, key, tn _ _ (ln "k" Z.source ht (Nat.le_sub_one_of_lt hg) (by simp [shapes, Bf16.shapes]) (.inr rfl)) (by simp [shapes, Bf16.shapes]) (mem_range.1 hc)]
  have src {g} (hg : g < Z.heads) {a a' : ℕ → ℚ} (ha : ∀ j < Z.sources, a j = a' j) : source Z w g a = source Z w' g a' :=
    sum_congr rfl fun j l => congrArg₂ _ (agree₂ h "heard" Z.head Z.source (Nat.le_sub_one_of_lt hg) (Nat.le_sub_one_of_lt (mem_range.1 l))) (ha j (mem_range.1 l))
  have sc {t g} (ht : t < n) (hg : g < Z.heads) (j) (hj : j < n) : score Z B.rows w x t g j = score Z B.rows w' x' t g j := sum_congr rfl fun c l => by rw [q ht hg c l, src hg fun _ m => k hj m c l]
  have sn (t) : seen B.rows w t = seen B.rows w' t := by rw [seen, agree₂ h "far" number piece (Nat.zero_le _) (Nat.zero_le _)]; rfl
  have sc' {t g} (ht : t < n) (hg : g < Z.heads) (j) (m : j ∈ seen B.rows w' t) := sc ht hg j ((mem_Icc.1 m).2.trans_lt ht)
  have rf {t g} (ht : t < n) (hg : g < Z.heads) : reference Z B.rows w x t g = reference Z B.rows w' x' t g := by
    rw [reference, least, sn, sc ht hg t ht, fold_congr (sc' ht hg), show mass _ _ = mass _ _ from funext fun _ => sum_congr rfl fun j m => by rw [sc' ht hg j m]]; rfl
  refine ⟨fun t ht d hd => congrArg nearest (congrArg₂ (· + ·) (hx t ht d hd) (sum_congr rfl fun g l => sum_congr rfl fun c m => congrArg₂ (· * ·) ?_ ?_)), fun band offset ⟨Λ, κ, a, b⟩ => ⟨Λ, κ, fun g hg => ?_, fun t ht g hg => ?_⟩⟩
  · have hg := mem_range.1 l
    have wt (j) (u : j ∈ seen B.rows w' t) : weight Z B.rows w x t g j = weight Z B.rows w' x' t g j := by rw [weight, rf ht hg, sc' ht hg j u, weight]
    rw [mixed, mixed, mean, mean, sn, sum_congr rfl wt]
    congr 2; exact (sum_congr rfl fun j u => congrArg₂ (· * ·) (wt j u) (src hg fun _ v => congrArg nearest (ln "v" Z.source ((mem_Icc.1 u).2.trans_lt ht) (Nat.le_sub_one_of_lt v) (by simp [shapes, Bf16.shapes]) (.inr rfl) c (mem_range.1 m))))
  · simpa [channel, Nat.div_add_mod] using h ("o", each [Z.d] ++ channel Z.head) (by simp [shapes, Bf16.shapes]) _
      (o ((ok_zero.update (v := Z.head) (Nat.le_sub_one_of_lt (mem_range.1 l))).update (v := Z.d) (Nat.le_sub_one_of_lt hd)) (mem_range.1 m))
  · simpa +contextual only [extent, fun t ht => k (t := t) ht hg] using a g hg
  · simpa +contextual only [extent, q ht hg, rf ht hg, sn, sc' ht hg, sc ht hg, fun a => src hg (a := a) fun _ _ => rfl] using b t ht g hg
end KL.Far
