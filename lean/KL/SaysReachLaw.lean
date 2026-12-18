-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysReachLaw.lean: what the numbers of the integer family follow in the class far. After CardsSays. -/
import KL.CardsSays
import KL.SaysReachInts
set_option compiler.extract_closed false
namespace KL.Says.Menu.Chunks
open Finset Real
open StatementLanguage hiding Model
open Reach.Int (halving)
/-- The first chunk is as a request of 8,192 rows. Past it each key's weight follows exp from the best score of the row, and the divisor gains a bit where the keys double.
The factor on late queries follows its words. -/
def Follows (N : Numbers) (a : Architecture) (i k : ℕ) (X : Ints.Stream → Ints.Input) : Operation → Prop
  | .attention A => Ints.Follows N.toNumbers 8192 a.width i k X (.attention A) ∧ (Joined.IsJoined (N.layer i).heads.curve N.step N.share 2048 ∧ N.share 0 = 2 ^ N.live ∧ a.context ≤ 8192 * 2 ^ N.finer) ∧
      ∀ f ∈ A.queryFactor, N.factor 0 = 2 ^ N.bits ∧ ∀ s, f.slope = .value s → ¬s.negative ∧ IsWarmth (s.mantissa * 10 ^ s.exponent) ((a.context - 1 + f.offset) / f.step + 1) N.factor
  | o => Ints.Follows N.toNumbers 0 a.width i k X o
def joinOk (c : KL.Ints.Cells) : Bool := Joined.joinOk (Reach.Int.near c) halving
theorem warm [KL.Menu.Depth] [Reach.Deal] [KL.Sized.Shape] {c M w v n x y} (f : (Reach.Int.family c).Format v) (up : (Reach.Int.family c).on 0 v "family" = 1) (le : n ≤ 2 ^ 17) : let N := numbers c M w v
    ∀ f ∈ (mixer x y (heats v)).queryFactor, N.factor 0 = 2 ^ N.bits ∧ ∀ s, f.slope = .value s → ¬s.negative ∧ IsWarmth (s.mantissa * 10 ^ s.exponent) ((n - 1 + f.offset) / f.step + 1) N.factor := by
  intro N g m
  obtain ⟨⟨u, -⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
  have k := warm_of (a := Reach.Int.warmth.toArray) (by decide +kernel)
  have e (j) (l : j < 32) : N.factor j = Reach.Int.warmth.toArray.getD j 0 := ((congrArg (v 0 "words/warm" [·]) (Nat.mod_eq_of_lt l)).trans ((warm_is f up l).trans (if_pos u))).trans (by simp)
  refine ⟨e 0 (by omega), fun s z => ?_⟩; cases z
  refine ⟨by simp, (e 0 (by omega)).symm ▸ k.1, fun j l => ?_⟩
  have l' : j < 32 := by simp only [late] at l; omega
  rw [e j l', e 0 (by omega)]; convert k.2 j l' using 5; norm_num
end KL.Says.Menu.Chunks
