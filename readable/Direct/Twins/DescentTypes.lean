-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the descent's types. -/
import Direct.Twins.Stage
import Direct.Twins.Defer
import Direct.Unmade
import Protocol.Large
import Prover.Mind
import Direct.Twins.Tiles
import Direct.Choices
noncomputable section
namespace Readable.Direct
section
variable [Setting] {ω : World} {α β α' β' γ δ : Type} [Sem α β] [Sem α' β'] [Sem γ δ]
instance semSum : Sem (α ⊕ α') (β ⊕ β') := ⟨fun ω => Sum.LiftRel (den ω) (den ω), fun le => .mono (fun _ _ => Sem.mono le) fun _ _ => Sem.mono le⟩
@[den] theorem den_inl {a : α} {b} : den ω a b → den ω (.inl a : α ⊕ α') (.inl b) := .inl
@[den] theorem den_inr {a : α'} {b} : den ω a b → den ω (.inr a : α ⊕ α') (.inr b) := .inr
@[den] theorem den_sumCases {x : α ⊕ α'} {y} {f : α → γ} {g f' g'} : den ω x y → den ω f f' → den ω g g' →
    den ω (Sum.casesOn (motive := fun _ => γ) x f g) (y.elim f' g') := fun h a b => by cases h; exacts [(den_app a ‹_› :), (den_app b ‹_› :)]
end
twin_structure Descent Move
variable [Setting] {ω : World}
@[den] theorem den_formWeights {f : Form} {n} : den ω (f.weights n) (dense.V [n] ((List.range n).map (residue <| f.coef ·))) := by
  intro ω le s st a s' k last result means run
  refine (den_app (den_app dense.den (den_refl ω _)) (den_refl ω _) :) ω le_rfl s st a s' k last result means (Eq.trans ?_ run)
  simp [Form.weights, lateFactors, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, means.plain.1]
end Readable.Direct
