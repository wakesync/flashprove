-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopCompiled.lean: the compiler's theorem on binding, read on a proof system with a layout.
-/
import FaceProof.IopSound
import FaceProof.IopAcceptsWhole
import FaceProof.LinkedSound
import FaceProof.ProverGeneral

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve.Iop.Proof
open VerifiableInference Compiler

variable {Weights Safeguard Verdict : Type} {iop : Protocol Weights Safeguard Verdict} {layout : ProtocolLayout iop.Name}

theorem iopCompilerBinds {Name Secret : Type} {scheme : Scheme Name Secret} {one : SchemeLayout Name} {pieces queries} (decodes : scheme.Decodes)
    (regular : (scheme.word.2.tree one.word).Regular)
    (few : ∀ secret randomness, ((scheme.dress one).salted.commit pieces secret randomness).asExperimentStep.QueryBound queries) :
    Binds ((scheme.dress one).salted.commit pieces) ((scheme.dress one).salted.extractor scheme.extract) fun q => collisionError (q + queries) := fun sample =>
  Compiler.Proof.commit_binds (system := ⟨Secret, Unit, fun _ => (), (scheme.dress one).salted.Randomness, Unit, fun _ _ => none, sample,
    (scheme.dress one).salted.commit pieces, fun _ _ _ _ => .done (), fun _ _ _ _ => .done false⟩) (part := (scheme.dress one).salted) (pieces := pieces)
    (extract := scheme.extract) (fun t => t) (fun _ _ => rfl) ⟨regular, fun string secret randomness => ⟨(decodes string secret randomness.1).1, fun point p =>
      ⟨((decodes string secret randomness.1).2 point p).1, (extract_sampled _ p _ _).trans ((decodes string secret randomness.1).2 point p).2⟩⟩⟩ few

end FlashProve.Iop.Proof
