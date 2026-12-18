-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ZkLift.lean: tables of salts beside the random choices keep hiding and completeness, and give the form. -/
import KL.Service
import FaceProof.IopArgumentToy
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference CodeToy.Argument
open scoped ENNReal Classical
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {family : Iop.Family T.Mode T.Weights Safeguard Verdict}
  {provers : Iop.Provers family Secrets Tape} (laws : Iop.Hiding provers Report) (uniform : laws.honest.Draws) (trees leaves : ℕ)
  {layout : Iop.FamilyLayout T.Mode family.Name T.Proof} {admits : T.Mode → List ClientRequest → Prop}

def unsalt (b : Iop.Before (saltedTypes T) Secrets) : Iop.Before T Secrets := ⟨b.secrets, b.string, b.batch, b.coins, b.randomness.1⟩

theorem runs_unsalt {b} (run : (saltedLaws laws uniform trees leaves).honest.Runs b admits) : laws.honest.Runs (unsalt b) admits :=
  ⟨run.1, run.2.1, by rw [show laws.honest.sample = _ from uniform.laws.1.symm]; exact (mem_withSalts.1 run.2.2.1).1, run.2.2.2⟩

def hides_salted {leak opens serves spare abort} (h : laws.honest.Hides leak admits opens serves spare abort) :
    (saltedLaws laws uniform trees leaves).honest.Hides leak admits opens serves spare abort where
  offline := h.offline
  places := h.places
  online := h.online
  abort := h.abort
  few := h.few
  rare := h.rare
  commitments secrets string coins places start few := by
    have := h.commitments secrets string coins places start few
    rw [← uniform.laws.1] at this
    exact (dominated_withSalts (fun _ => rfl) fun _ => rfl).2 this
  batch b tosses run := by
    have := h.batch _ tosses (runs_unsalt laws uniform trees leaves run)
    rw [← uniform.laws.2] at this
    exact (dominated_withSalts (fun _ => rfl) fun _ => rfl).2 this
  masks b tosses run valid tape mem kept := h.masks _ tosses (runs_unsalt laws uniform trees leaves run) valid tape.1
    (by rw [← uniform.laws.2]; exact (mem_withSalts.1 mem).1) kept
  abortOffline secrets string coins start := by
    have := h.abortOffline secrets string coins start
    rw [← uniform.laws.1, ← mean_withSalts _ trees leaves 32] at this
    exact this
  abortOnline b run := by
    have := h.abortOnline _ (runs_unsalt laws uniform trees leaves run)
    rw [← uniform.laws.2, ← mean_withSalts _ trees leaves 40] at this
    exact this

theorem unguessable_salted {guess} (h : laws.honest.LeavesUnguessable (layout.at family) admits guess) :
    (saltedLaws laws uniform trees leaves).honest.LeavesUnguessable (layout.at (T := saltedTypes T) family) admits guess where
  offline secrets string coins start := by
    have := h.offline secrets string coins start
    rw [← uniform.laws.1] at this
    exact (unguessable_withSalts (fun _ => rfl) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩).2 this
  online b tosses run := by
    have := h.online _ tosses (runs_unsalt laws uniform trees leaves run)
    rw [← uniform.laws.2] at this
    exact (unguessable_withSalts (fun _ => rfl) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩).2 this

theorem apart_salted (h : laws.honest.Apart (layout.at family)) : (saltedLaws laws uniform trees leaves).honest.Apart (layout.at (T := saltedTypes T) family) :=
  ⟨h.pieces, h.cells, h.names, fun mode secrets string coins r => h.seals mode secrets string coins r.1⟩

theorem fill_drawn {first table} (mem : table ∈ (saltLaw trees leaves first).support) : (fill first table).val = table :=
  congrArg Subtype.val (dif_pos (show Salts.Full table first from fun index => (length_zeroSalts mem index).symm))

theorem form_salted {sizes free} (small : (laws.honest.dress (layout.at family) uniform).Small admits sizes) (within : (laws.honest.dress (layout.at family) uniform).Within trees leaves) :
    ((saltedLaws laws uniform trees leaves).laidOut layout (saltedDraws trees leaves uniform.sample uniform.tape free) (saltedUniform laws uniform trees leaves)).honest.Form admits sizes := by
  have laid := form_ofUnsalted small within
  exact form_atSalts (T := saltedTypes T) (honest := (saltedLaws laws uniform trees leaves).honest.dress (layout.at (T := saltedTypes T) family) (saltedUniform laws uniform trees leaves))
    (σ := (·.2)) (τ := fun _ tape => tape.2) (σ' := fun r => (fill 32 r.2).val) (τ' := fun _ tape => (fill 40 tape.2).val) laid
    (fun r mem => fill_drawn trees leaves (mem_withSalts.1 mem).2) (fun _ tape mem => fill_drawn trees leaves (mem_withSalts.1 mem).2)
    (fun _ tape => (tape.1, (fill 40 tape.2).val)) (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl
end KL
