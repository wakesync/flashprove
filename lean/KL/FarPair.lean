-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarPair.lean: what a bound frame fixes of attention, in the far function and in the exact one. -/
import KL.Bf16Once
namespace KL.Far
open Finset Spec Bf16
variable (Z : Frame) (w : Layer) (i : ℕ)
/-- A head reads one key head, the same in both functions, or adds nothing to the stream in either. -/
def Paired : Prop := ∀ h < Z.heads, (∃ g < Z.sources, ∀ a, Far.source Z w h a = a g ∧ Bf16.source Z w h a = a g) ∨ ∀ d < Z.width, ∀ mixed, line 128 mixed (w "o") [d, h] = 0
/-- A far layer sees all keys, turns none, and scales queries by public numbers. Any other sees its chunk, and turns by the tables at the place in the chunk. The exact function, whose requests fit a chunk, lacks the heats. Which layers are far, and the numbers, are the frame's: any or none. -/
def Placed : Prop := ∀ x t g, ∀ c < 128, let n := Z.turns; let q := (line Z.width (input Z w x t) (w "q") [g, ·]); let k := (line Z.width (input Z w x t) (w "k") [g, ·])
  if Z.isFar i then seen n w t = Icc 0 t ∧ query Z n w x t g c = nearest (Z.heat (min ((t + 1) / n) 16) / 2 ^ 16 * (66856 / 2 ^ 16 * q c)) ∧ key Z n w x t g c = nearest (k c) ∧
    (t < n → Bf16.query Z w x t g c = nearest (66856 / 2 ^ 16 * q c) ∧ Bf16.key Z w x t g c = nearest (k c))
  else seen n w t = Icc (t / n * n) t ∧ query Z n w x t g c = nearest (turned (w "turn_q") (t % n) q c) ∧ key Z n w x t g c = nearest (turned (w "turn_k") (t % n) k c)
variable {Z w i}
/-- Up to the last row of the first chunk, both functions see the same keys and form the same queries and keys of a stream. -/
theorem Placed.first (h : Placed Z w i) (x) {t} (early : t + 1 < Z.turns) (g) {c} (hc : c < 128) :
    seen Z.turns w t = range (t + 1) ∧ query Z Z.turns w x t g c = Bf16.query Z w x t g c ∧ key Z Z.turns w x t g c = Bf16.key Z w x t g c := by
  have h := h x t g c hc; have lt := Nat.lt_of_succ_lt early
  simp only [Nat.div_eq_of_lt early, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, zero_mul, ← Nat.range_succ_eq_Icc_zero] at h
  split_ifs at h; swap; · exact h
  exact ⟨h.1, by rw [h.2.1, (h.2.2.2 lt).1]; norm_num [heat_one (.inr rfl)], h.2.2.1.trans (h.2.2.2 lt).2.symm⟩
variable {X : Bf16.Whole} {T : Tensors} (F : X.Format T) (hi : i < X.Z.layers) (bound : X.Z.bound)
include F hi bound
theorem paired (few : 0 < X.Z.sources ∧ X.Z.sources < 2 ^ 100) : Paired X.Z (numbers T i) := fun h hh => by
  obtain ⟨g, m, one⟩ := F.sources hi few hh
  have s (a : ℕ → ℚ) : Bf16.source X.Z (numbers T i) h a = a g := (sum_congr rfl fun j l => by rw [one j (mem_range.1 l)]).trans (by simp [m])
  exact (F.heard hi bound few hh).imp (fun k => ⟨g, m, fun a => ⟨(sum_congr rfl fun j l => by rw [k j (mem_range.1 l)]).trans (s a), s a⟩⟩)
    fun k d l _ => sum_eq_zero fun c u => mul_eq_zero_of_right _ (k.2 d l c (mem_range.1 u))
theorem placed_of (some : 0 < X.Z.turns) : Placed X.Z (numbers T i) i := fun x t g c hc => by
  obtain ⟨far, hot, still⟩ := F.pinned hi bound
  replace hot : heat X.Z.turns (numbers T i) t = _ := hot _ (min_le_right ..)
  simp only [seen, query, key, Bf16.query, Bf16.key, hot, far]
  split_ifs with z; swap; · simp
  have u t m a := still z t m c hc a
  exact ⟨rfl, by rw [(u _ (Nat.mod_lt t some) _).1], by rw [(u _ (Nat.mod_lt t some) _).2], fun m => ⟨by rw [(u t m _).1], by rw [(u t m _).2]⟩⟩
end KL.Far
