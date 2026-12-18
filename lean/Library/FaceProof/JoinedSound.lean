-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/JoinedSound.lean: lemmas on chances and averages.
-/
import Face.CompilerProver
import Face.RoundForm
import HashCoreProof.FS.Cells

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

/-! ## Chances -/

theorem chance_avg {Label : Type} (names : List Label) (event : List Bytes → Prop) :
    chance names event = avg fun v : {n // n ∈ names} → Digest => if event (names.attach.map fun n => digestBytes (v n)) then 1 else 0 := by
  rw [chance, prob_uniform]; rfl

theorem chance_never {Label : Type} {names : List Label} {event : List Bytes → Prop} (no : ∀ c, ¬ event c) {e : ℝ≥0∞} :
    chance names event ≤ e := by
  rw [chance_avg]
  exact avg_le fun _ => by simp [no]

theorem avg_pick {I J A : Type} [Fintype J] [Fintype A] [Nonempty A] {_ : Fintype (I → A)} {_ : Fintype (J → A)} (ι : I → J)
    (inj : Function.Injective ι) (F : (I → A) → ℝ≥0∞) : avg (fun a : J → A => F fun i => a (ι i)) = avg F := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range ι) fun _ => A).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective ι inj).symm (Equiv.refl A)) (Equiv.refl _))
  have : (fun a : J → A => F fun i => a (ι i)) = fun a => (fun z => F z.1) (e a) := rfl
  rw [this]
  refine (avg_equiv e fun z => F z.1).trans ?_
  rw [avg_prod]
  exact avg_const (avg F)

theorem chance_le_of_imp {Label : Type} {names : List Label} {p q : List Bytes → Prop}
    (h : ∀ c, c.length = names.length → p c → q c) : chance names p ≤ chance names q := by
  rw [chance_avg, chance_avg]
  exact avg_mono fun v => ind_mono (h _ (by simp))

end FlashProve.Compiler
