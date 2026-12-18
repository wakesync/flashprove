-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperLayers.lean: Super's format follows from its one-time rules, and a row reads only its own request. -/
import KL.SuperBody
import KL.SuperCut
import KL.SuperBounds
namespace KL.Super
open Finset Function Spec Axis
open Nemotron (Has In row vals_each update_other cell)
open Nemotron.Axis
variable {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {S old : Site} {r : ℕ → Row} {L : Starts}
/-- A site of the stream. -/
def Site.good (S : Site) : Prop := S.ok ∧ S.main ∧ S.named ∧ S.C.main ∧ S.C.cap = 18 ∧ S.C.point ≤ 54
theorem Kept.words {key K w} (h : Kept (cutWords key K) w) : (∀ c < 4096, |w (key ++ "_keep") [c / 512]| ≤ K) ∧ ∀ p ≤ 54, let ε := 2 ^ p * ∑ k ∈ range 8, w (key ++ "_least") [k]; 0 ≤ ε ∧ ε ≤ 2 ^ p * 2 ^ 25 ∧ ε ≤ 2 ^ 100 := by
  have q (k) (m : k ∈ range 8) : 0 ≤ w (key ++ "_least") [k] ∧ w (key ++ "_least") [k] ≤ 2 ^ 22 := (h _ (.tail _ (.head _))).1 [k] (.cons (Nat.le_of_lt_succ (mem_range.1 m)) .nil)
  refine ⟨fun c hc => abs_le.2 ((h _ (.head _)).1 [c / 512] (.cons (show _ ≤ 7 by omega) .nil)), fun p hp => ?_⟩
  have := mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ _ fun k m => (q k m).2).trans (show _ ≤ 2 ^ 25 by simp)) (two_pow_pos p).le; have := two_pow_le hp
  exact ⟨mul_nonneg (two_pow_pos p).le (sum_nonneg fun k m => (q k m).1), by omega, by omega⟩
theorem walk_congr {f} {k k' : ℕ → Token} {t} (h : ∀ j ≤ t, k j = k' j) : walk f k t = walk f k' t := by
  induction t with
  | zero => rw [walk, walk, h 0 le_rfl]
  | succ t ih => rw [walk, walk, ih fun j m => h j (by omega), h _ le_rfl]
/-- A function of rows, on the rows of t's own request. -/
def own (B : Batch) (L : Starts) (a s : ℕ) (f : (ℕ → Row) → ℕ → Row) (r : ℕ → Row) (t : ℕ) : Row := f (request B L a s r t) (t - B.start L a s t)
/-- Rows by the start of the request and the place in it. -/
theorem own_eq {f : (ℕ → Row) → ℕ → Row} (hf : ∀ {t ρ ρ'}, (∀ j ≤ t, ρ j = ρ' j) → f ρ t = f ρ' t) (R : ℕ → ℕ → Row) :
    own B L a s f (fun t => R (B.start L a s t) (t - B.start L a s t)) = fun t => f (R (B.start L a s t)) (t - B.start L a s t) := funext fun t => hf fun j hj => by
  have le : B.start L a s t ≤ t := start_le
  simp only [request, show B.start L a s (B.start L a s t + j) = B.start L a s t from start_between (Nat.le_add_right ..) (by omega), Nat.add_sub_cancel_left]
end KL.Super
