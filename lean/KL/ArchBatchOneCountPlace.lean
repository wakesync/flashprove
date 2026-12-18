-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOneCountPlace.lean: for batches of kits with one count, an honest part names its own place, and a client's check is that of KL/ArchTop.
Limits. Those at the heads of KL/ArchBatchOwnPlaceTop and KL/ArchBatchProgram. -/
import KL.ArchBatchOneCountTop
import KL.ArchBatchOwnPlaceTop
import KL.ArchBatchProgram
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Proof.Placed
open CommitAndProve (mem_after mem_ended)
theorem oneCount {K : Keyed.Kits} {Y : K.Outers} {Key : Type} {provider : Y.Made → K.Provider} {key : Key → Y.seals.Place} {home index model safeguards inner count} (k : ∀ x w s kit, Numbered ((provider x).service w s kit)) :
    (OneCount.batched Y provider key home index model safeguards inner count).byKey.Numbers (2 ^ 32) := fun f _ _ _ out m i lt =>
  (after (pasting (g := id) (kitsDirect (P := .behind Y.make provider) (fun w s kit => behind (k · w s kit)) _ _ _)) (fun _ _ _ m => mem_ended m ▸ rfl) f out m i lt).imp_right
    fun e _ _ _ _ _ _ => ⟨refused fun _ => noFile e, fun _ => refused fun _ => noFile e⟩
end KL.Keyed.InBatches.Proof.Placed
namespace KL.Arch.InBatches
open KL.Final CommitAndProve.Architecture CommitAndProve.Architecture.FromKeyed
open CommitAndProve.Preprocessing (BatchedByKey)
open KL.Keyed.InBatches.Proof
variable [Lifetime] {copies : ℕ}
/-- **An honest part names its own place**, for kits with one count. -/
theorem partsNameTheirPlace_withOneCount (runs : Kits.Runs copies) (placings planner) : (Kits.scheme runs placings planner).PartsNameTheirPlace :=
  byKeyInBatches_names fun pp => BatchedByKey.ifPasses_names fun passes => let run := runs pp passes.toPasses
    (Proof.movedNames (P := Kits.roomKeys passes.toPasses run) (Admits := fun place => (pp.kit place.1).Admitted place.2) (Kits.faithful passes.toPasses run)
      ((Placed.oneCount (Y := Keyed.Beside.outers passes.beside) fun _ w s kit => Placed.behind fun i => Placed.forKit (run.rules i) kit _ w s).names fun m _ y => Placed.short ((passes.each m.1).rooms.setup m.2.1) y.2)).mono fun _ _ y => y.2
/-- **Steps 3, 5 and 7 are those of KL/ArchTop**, whatever runs, rules and laws. -/
theorem sameChecks_withOneCount (runs : Kits.Runs copies) (placings planner) (rule : Keyed.SeveralKits.Rule copies) (other pp) (passes : Keyed.Once.Kits.Passes copies pp) :
    let X := Kits.scheme runs placings planner; let Y := forKits planner rule other; ((X.links pp).argument (X.group pp)).SameChecks ((Y.links pp).argument (Y.group pp)) := by
  show (checked (Kits.named runs placings pp) _ _ _ _).SameChecks (linkedOfOne (Arch.Kits.named rule other pp) ..)
  rw [show Kits.named runs placings pp = _ from dif_pos passes, show Arch.Kits.named rule other pp = _ from dif_pos passes]
  exact Proof.ofSame (sameVerifier_withOneCount ..) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ .rfl
end KL.Arch.InBatches
