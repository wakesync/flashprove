-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.BatchNames
import Proofs.Keyed.Outer

/-! The page's names of batches are the implementation's, for matching protocols. -/

noncomputable section
namespace Proofs.Names
open Statements Proofs.Compiler
open FlashProve.Compiler (Committed LinkProof finished)
local notation "srcCheck" => FlashProve.Compiler.Check.at
variable {α β W G : Type} {h : Hash}

/-- The name as the implementation has it. -/
def stateOf (P : HolographicProtocol) (h : Hash) (c : Commitment × Commitment) (π : P.Proof) : Option Bytes :=
  (Check.at (ruledHash h) (P.checkBatch π.1 π.2.1 c π.2.2)).bind fun t => if t.2.2.2.pending = [] then some t.2.2.2.state else none

theorem name_eq (P : HolographicProtocol) (h c π) : (P.batchDigest c π).evaluate h = stateOf P h c π := by
  simp only [HolographicProtocol.batchDigest, DeterministicAlgorithm.evaluate_bind, evaluate_workRuled, stateOf, Check.at]
  obtain _ | ⟨_, _, _, s, _ | _⟩ := DeterministicAlgorithm.evaluate (ruledHash h) (P.checkBatch π.1 π.2.1 c π.2.2).run <;> rfl

theorem name_outers {M : Type} {P : HolographicProtocol} {p} {m : M} {modes : FlashProve.Compiler.Modes (M × KL.Tag) W G ℕ} {X : KL.Paths.Outer modes} (k : P.Outers p m modes X)
    (h c) (key : IndexKey) (files : ProofStrings) : (X.name c (P.outerProof m (p, key, files))).evaluate (ruledHash h) = (P.batchDigest c (p, key, files)).evaluate h := by
  rw [name_eq, KL.Paths.Outer.name, Src.evaluate_bind, Src.evaluate_pure]
  exact k.ended_eq _ key c files fun t => if t.pending = [] then some t.state else none

end Proofs.Names
