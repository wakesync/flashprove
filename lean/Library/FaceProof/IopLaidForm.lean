-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopLaidForm.lean: the lemma freshIn_map, and the field oneRelease of Small.
-/
import FaceProof.IopAcceptsWhole
import FaceProof.IopCompileHides

set_option autoImplicit false
noncomputable section
open VerifiableInference

namespace FlashProve.Iop.Proof
open Compiler
variable {Name α Secret : Type}

theorem freshIn_map {Ω V V' : Type} {law : PMF Ω} {value : Ω → V} {length replace replace'} (F : V → V') (swap : ∀ salt x, F (replace salt x) = replace' salt (F x))
    (fresh : FreshIn law value length replace) : FreshIn law (fun ω => F (value ω)) length replace' := by
  have := congrArg (PMF.map F) fresh
  simp only [PMF.map_comp, PMF.map_bind, Function.comp_def, swap] at this
  exact this

variable [DecidableEq Name]

omit [DecidableEq Name]
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {family : T.Mode → Compiler.Protocol T.Weights Safeguard Verdict} {Tape : T.Mode → Type} (honest : Compiler.Honest family Secrets Tape Report) (σ : T.Randomness → Salts) (τ : ∀ mode, Tape mode → Salts)

/-- The field oneRelease of Small. -/
def OneRelease : Prop := ∀ mode secrets randomness,
  let both mode : Σ protocol : Compiler.Protocol T.Weights Safeguard Verdict, protocol.Committers :=
    ⟨(family mode).commitments, (honest.committers mode secrets randomness).model, (honest.committers mode secrets randomness).safeguard⟩
  both mode = both honest.first

end FlashProve.Iop.Proof
