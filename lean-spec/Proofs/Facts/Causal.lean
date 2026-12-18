-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalRunBf16
import KL.EvalRunGeneral
import KL.EvalRunHybrid
import KL.EvalRunTransformer
import Proofs.Goals.EvalStructure

open Statements KL.Eval

theorem Proved.evaluationIsCausal : delta% Statements.Goal.evaluationIsCausal := by
  have all {S : Scheme} (c : S.Causal) (N : Network S) (text : List ℕ) (i t) (lt : t < text.length) : N.streams text i t = N.streams (text.take (t + 1)) i t := by
    refine N.steps_causal c _ _ _ t fun j le => Prod.ext (c.embed _ _ _ j fun k m => ?_) rfl
    show text.getD k 0 = (text.take (t + 1)).getD k 0
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, show k < t + 1 by omega]
  intro S m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  exacts [all Transformer.causal, all Hybrid.causal, all General.causal, all (Bf16.causalWith _)]
