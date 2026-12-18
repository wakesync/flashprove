-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopCompileHides.lean: salts that are read off the random choices neither give nor take honest-verifier zero knowledge; the compiled provers hide if the proof system does.
-/
import Face.IopCompileHides
import FaceProof.IopHidesDress

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Tape : T.Mode → Type}
  (honest : Honest protocol Secrets Tape Report) (σ : T.Randomness → Salts) (τ : ∀ mode, Tape mode → Salts)

def Honest.atSalts : Honest (fun mode => (protocol mode).salted) Secrets Tape Report :=
  { honest with
    committers := fun mode secrets r => (honest.committers mode secrets r).salted (σ r)
    strategy := fun mode secrets r tape requests => (honest.strategy mode secrets r tape requests).salted (τ mode tape)
    slot := honest.slot, seededTape := honest.seededTape }

theorem hides_atSalts {leak admits bounds} (h : honest.Hides leak admits bounds) : Nonempty ((honest.atSalts σ τ).Hides leak admits bounds) := by
  have kept (mode secrets string coins) : (honest.atSalts σ τ).KeptOffline mode secrets string coins = honest.KeptOffline mode secrets string coins :=
    funext fun r => kept_ofUnsalted honest 0 0 mode secrets string coins (r, σ r)
  have shown (mode secrets string coins) : (honest.atSalts σ τ).offline mode secrets string coins = honest.offline mode secrets string coins :=
    funext fun r => offline_ofUnsalted honest 0 0 mode secrets string coins (r, σ r)
  have runs (before) (run : (honest.atSalts σ τ).Runs before admits) : honest.Runs before admits := ⟨run.1, run.2.1, run.2.2.1, kept .. ▸ run.2.2.2⟩
  have play (before : Before T Secrets) (tosses tape) : ((honest.atSalts σ τ).play before tape tosses).Alike (honest.play before tape tosses) :=
    play_ofUnsalted honest 0 0 before (σ before.randomness) (tape, τ _ tape) tosses
  have bit (before : Before T Secrets) (tosses) : (fun tape => ((honest.atSalts σ τ).play before tape tosses).result.2 = true) =
      fun tape => (honest.play before tape tosses).result.2 = true := funext fun tape => congrArg (·.2 = true) (play before tosses tape).2.1
  have view (before : Before T Secrets) (tosses) : ((honest.atSalts σ τ).view before · tosses) = (honest.view before · tosses) :=
    funext fun tape => view_ofUnsalted honest 0 0 before (σ before.randomness) (tape, τ _ tape) tosses
  exact ⟨{ h with
    commitments := fun secrets string coins places long few => by
      have := h.commitments secrets string coins places long few
      rw [← kept, ← shown] at this
      exact this
    batch := fun before tosses run => by
      have := h.batch before tosses (runs _ run)
      rw [← shown, ← bit, ← view] at this
      exact this
    masks := fun before tosses run valid tape mem yes => (masks_ofUnsalted honest 0 0 before (σ before.randomness) (tape, τ _ tape) _).2
      ((congrArg (honest.MasksFollow before tape ·.1) (play before tosses tape).2.1).mpr
        (h.masks before tosses (runs _ run) valid tape mem ((congrFun (bit before tosses) tape).mp yes)))
    abortOffline := fun secrets string coins long => (tsum_congr fun r => congrArg (_ * List.sum ·)
      (map_held' honest 0 0 _ _ _ _ (r, σ r) _ fun _ _ => dropped_salted _ _)).le.trans (h.abortOffline secrets string coins long)
    abortOnline := fun before run => (tsum_congr fun tape => congrArg (_ * ·)
      ((congrArg (·.2.dropped) (attempt_ofUnsalted honest 0 0 before (σ before.randomness) (tape, τ _ tape))).trans (dropped_salted _ _))).le.trans
        (h.abortOnline before (runs _ run))
    leavesOffline := fun secrets string coins long => by
      have := h.leavesOffline secrets string coins long
      have both := fun r => leaves_ofUnsalted honest 0 0 honest.first secrets string coins (r, σ r)
      dsimp only at this both
      rw [← kept, ← shown, ← funext fun r => (both r).1, ← funext fun r => (both r).2] at this
      exact this
    leavesOnline := fun before tosses run => by
      have := h.leavesOnline before tosses (runs _ run)
      rw [← bit, ← view, ← funext fun tape => (play before tosses tape).leaves.1, ← funext fun tape => (play before tosses tape).leaves.2] at this
      exact this }⟩

end FlashProve.Compiler

namespace FlashProve.Iop.Proof
open VerifiableInference Compiler

theorem compiledProversHide {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
    {provers : Provers family Secrets Tape} (laws : Hiding provers Report) (layout draws uniform) {leak admits} {bounds : HidingBounds}
    (hides : laws.honest.Hides leak admits bounds.opens bounds.serves bounds.spare bounds.abort)
    (unguessable : laws.honest.LeavesUnguessable (layout.at family) admits bounds.guess) (apart : laws.honest.Apart (layout.at family)) :
    Nonempty ((laws.laidOut layout draws uniform).honest.Hides leak admits bounds) :=
  let ⟨kept, _⟩ := laidOutHides (draws := uniform) hides unguessable apart
  hides_atSalts (laws.honest.dress (layout.at family) uniform) (draws.salts ·) (draws.batchSalts · ·) kept

end FlashProve.Iop.Proof
