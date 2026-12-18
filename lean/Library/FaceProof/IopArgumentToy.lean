-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopArgumentToy.lean: two lemmas on proof systems with drawn salts.
-/
import Face.IopArgumentToy
import FaceProof.OneRequestCore

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open VerifiableInference MeasureTheory

namespace FlashProve.Compiler

section fill
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Tape : T.Mode → Type}
  {honest : Honest protocol Secrets Tape Report} {σ σ' : T.Randomness → Salts} {τ τ' : ∀ mode, Tape mode → Salts}

theorem freshIn_support {Ω V : Type} {law : PMF Ω} {value value' : Ω → V} {length replace} (same : ∀ ω ∈ law.support, value' ω = value ω)
    (fresh : FreshIn law value length replace) : FreshIn law value' length replace := by
  unfold FreshIn at fresh ⊢
  refine (Drawn.bind_congr_support fun ω mem => ?_).trans (fresh.trans (Drawn.bind_congr_support fun ω mem => ?_))
  · exact congrArg PMF.pure (same ω mem)
  · simp only [same ω mem]

/-- Tables that agree wherever they are drawn give the same form. -/
theorem form_atSalts {admits sizes} (form : (honest.atSalts σ τ).Form admits sizes) (first : ∀ r ∈ (lawOf honest.sample).support, σ' r = σ r)
    (each : ∀ mode, ∀ tape ∈ (lawOf (honest.seededTape mode)).support, τ' mode tape = τ mode tape) (ρ : ∀ mode, Tape mode → Tape mode)
    (blind : ∀ mode secrets r tape, honest.strategy mode secrets r (ρ mode tape) = honest.strategy mode secrets r tape) (moved : ∀ mode tape, τ mode (ρ mode tape) = τ' mode tape)
    (one : Iop.Proof.OneRelease (honest.atSalts σ' τ')) : (honest.atSalts σ' τ').Form admits sizes := by
  have held (mode secrets) (r) (mem : r ∈ (lawOf honest.sample).support) : (honest.atSalts σ' τ').committers mode secrets r = (honest.atSalts σ τ).committers mode secrets r :=
    congrArg (honest.committers mode secrets r).salted (first r mem)
  have made (mode secrets r requests) (tape) (mem : tape ∈ (lawOf (honest.seededTape mode)).support) :
      (honest.atSalts σ' τ').strategy mode secrets r tape requests = (honest.atSalts σ τ).strategy mode secrets r tape requests :=
    congrArg (honest.strategy mode secrets r tape requests).salted (each mode tape mem)
  refine ⟨⟨form.draws, one, form.slots, fun secrets string coins start r mem => ?_, fun before run tape mem => ?_⟩, fun secrets string coins i replace kind => ?_,
    fun mode secrets r requests length replace kind => ?_⟩
  rotate_right
  · refine freshIn_support ?_ (form.saltsOnline mode secrets r requests length replace kind)
    exact fun tape mem => Prod.ext (made _ _ _ _ tape mem) rfl
  · have := form.offline secrets string coins start r mem
    unfold Strategies.release Honest.held at this ⊢
    rw [held _ _ r mem]
    exact this
  · have known := held before.batch.mode before.secrets _ run.2.2.1
    have old : (honest.atSalts σ τ).Runs before admits := ⟨run.1, run.2.1, run.2.2.1, by
      have kept := run.2.2.2
      unfold Honest.KeptOffline Honest.held at kept ⊢
      rwa [known] at kept⟩
    have := form.online before old tape mem
    unfold Honest.copies Honest.attempts Honest.offline Honest.held Honest.prover at this ⊢
    rw [known, made _ _ _ _ tape mem]
    exact this
  · have moved' := Iop.Proof.freshIn_map (replace' := fun salt both => (both.1.modify i (replace salt), both.2))
      (fun both => (both.1, fun mode tape requests => both.2 mode (ρ mode tape) requests)) (fun _ _ => rfl) (form.saltsOffline secrets string coins i replace kind)
    refine freshIn_support (fun r mem => Prod.ext ?_ (funext₃ fun mode tape requests => ?_)) moved'
    · unfold Honest.held
      rw [held _ _ r mem]
      rfl
    · show (honest.strategy mode secrets r tape requests).salted (τ' mode tape) = (honest.strategy mode secrets r (ρ mode tape) requests).salted (τ mode (ρ mode tape))
      rw [blind, moved]
end fill
end FlashProve.Compiler
