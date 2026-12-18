-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQ/AdaptiveMany.lean: a lemma on sums over lists of questions (sum_flatMap_asks).
-/
import FaceProof.FrontQ.AdaptiveGame
import Face.Seed
import Face.AdaptiveEach
import FaceProof.CountGaps
import FaceProof.HashEq
import FaceProof.FrontQ.GameSound
import FaceProof.FrontQ.CostBatch

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

theorem sum_flatMap_asks {X R : Type} {h : Hash} {W : Bytes → ℝ≥0∞} {B : ℝ≥0∞} {f : X → DeterministicOracleAlgorithm R} : ∀ {l : List X} {n : ℕ},
    l.length ≤ n → (∀ a ∈ l, ((asks h (f a)).map W).sum ≤ B) → ((l.flatMap fun x => asks h (f x)).map W).sum ≤ n * B
  | [], n, _, _ => by simp
  | a :: l, n + 1, le, each => by
    have := sum_flatMap_asks (l := l) (n := n) (Nat.le_of_succ_le_succ le) fun a m => each a (List.mem_cons_of_mem _ m)
    rw [List.flatMap_cons, List.map_append, List.sum_append, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add this (each a List.mem_cons_self)

end FlashProve.Compiler
