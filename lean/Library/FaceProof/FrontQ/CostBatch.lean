-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQ/CostBatch.lean: the cost of a silent check (Check.costs_silent).
-/
import FaceProof.FrontQ.CostCheck
import Face.TryingEach
import Face.CompilerService

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {goal : protocol.Goal} {error : Errors} {S : protocol.RoundByRound extract extract' goal error}
  {h : Hash} {H : Log}

theorem Check.costs_silent {α β : Type} {W : Bytes → ℝ≥0∞} {B : ℝ≥0∞} (quiet : ∀ qs, Silent qs → (qs.map W).sum = 0)
    {x : DeterministicOracleAlgorithm α} {f : α → Check β} (s : Silent (asks h x)) (hf : Check.Costs h H W (f (x.evaluate h)) B) :
    Check.Costs h H W (liftM x >>= f) B := by
  have d : Check.Does h (liftM x : Check α) (x.evaluate h) (asks h x) := Check.does_liftM.2 ⟨rfl, rfl⟩
  have e : Check.asked h (liftM x : Check α) = asks h x := d.2
  have := Check.costs_bind (B := 0) (B' := B) (x := (liftM x : Check α)) (f := f) (h := h) (H := H) (W := W)
    (fun _ => by rw [e]; exact (quiet _ s).le) fun a _ d' => by
      obtain ⟨rfl, -⟩ := Check.does_liftM.1 d'
      exact hf
  rwa [zero_add] at this
end FlashProve.Compiler
