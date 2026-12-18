-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchFiles.lean: batches for a setup and for rooms, where keys still name places: all four properties, for any provider that serves and hides. -/
import KL.ArchBatchSecure
import KL.ArchBatchSpun
import KL.ArchBatchPlacesTop
noncomputable section
namespace KL.Keyed.InBatches
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve (BatchOf)
open CommitAndProve.Preprocessing
open Lifetime (turns)
open scoped ENNReal Classical
variable [Lifetime]
namespace OneSetup
open Keyed.OneSetup (PublicParameters)
open Final.Proof
variable {pp : PublicParameters}
/-- One index serves all places. -/
def index (passes : pp.Passes) : DeterministicOracleAlgorithm (pp.files.Places → Paths.Indexed Tag) := (pp.files.sealing.make passes.first).bind fun made => .done fun _ => made
abbrev Serving (pp : PublicParameters) := Stamps → Provider (pp.files.Places × Tag) pp.files.Weights pp.files.Safeguard pp.files.tagged.model.Randomness pp.files.safeguardPart.Randomness
def keyed (passes : pp.Passes) (provider : Serving pp) : Batched 256 pp.files.Places pp.files.Weights pp.files.Safeguard Asked Unit :=
  batched (modes := pp.files.tagged) (place := id) pp.files.outer pp.files.safeguardPart (fun _ => pp.files.WellFormed) provider id (index passes) pp.files.extractor pp.files.safeguardExtractor (AsRun.OneSetup.inner passes) turns
abbrev forBatches (pp : PublicParameters) := batchRelation id (fun _ => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) pp.files.Admitted
theorem short (passes : Once.OneSetup.Passes pp) : FewAlg (index passes.toPasses) (2 ^ 49) Any := Indexed.Proof.few_map _ (Indexed.Proof.shortIndex passes.toPasses.setup passes.formed.1 _)
theorem secure (passes : Once.OneSetup.Passes pp) {provider : Serving pp} {ζ} (opened : ∀ x, Opens (modes := pp.files.tagged) (part := pp.files.safeguardPart) (provider x))
    (complete : ∀ x, Completeness (withTags Tag (forBatches pp)).withLinks (heldLinked (modes := pp.files.tagged) pp.files.outer pp.files.safeguardPart (fun _ => pp.files.WellFormed) provider id id x).argument (renewing pp.par.links pp.par.requests turns) 0)
    (hidden : let P := Provider.behind pp.files.outer.make provider; ZeroKnowledge (withTags Tag (forBatches pp)).withLinks (directLinked pp.files.tagged pp.files.safeguardPart (fun _ => pp.files.WellFormed) P (tagged id id)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator pp.files.tagged _ _ P (tagged id id) (AsRun.OneSetup.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1) (back : ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ) :
    (keyed passes.toPasses provider).named.Secure (forBatches pp) pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := passes.formed; have once := Final.Keyed.Proof.opensOnce passes.toPasses.setup; have counted := Indexed.OneSetup.Proof.counted (passes := passes.toPasses) formed.1; have few := Once.Proof.fewOnce formed.2.1 pp.files.onceFrame; have c := checked passes.accepted
  refine secureAhead (modes := pp.files.tagged) (place := id) (Y := pp.files.outer) (β := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) rfl (Once.Proof.honestAt formed.2.1 _ _ _ _) few (Once.Proof.fewPastesBy (x := pp.files.kernel.ownNames) · c.1.passes c.2.1 formed.2.1) passes.requests.2.2 opened complete
    ⟨oneModel (modes := pp.files.tagged) (model := pp.files.extractor) (ε := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) (sample := .done (fun _ => 0, fun _ => [])) (next := fun _ _ => none) (prove := fun _ _ _ _ => .done ((passes.toPasses.first, someTag), CodeToy.Argument.noFiles, none, none)) (once.1 (.done (fun _ => 0, fun _ => []))), oneSafeguard (modes := pp.files.tagged) once.2⟩
    hidden ⟨short passes, counted.2⟩ (fun x => Indexed.Proof.fewPasted (modes := Paths.held pp.files.tagged (pp.files.outer.direct x)) (place := id) (X := pp.files.sealing.held _) (Once.Proof.fewHeld (x := pp.files.kernel.ownNames) x c.1.passes c.2.1 formed.1 _))
    (Credit.Only.ruled (Q := Any) ((Final.Keyed.Proof.plainIndex formed.1 _).seq fun _ _ => trivial)) (fun h name => by rw [index, through_evaluate_bind]; exact Guarded.Formed.honest formed.1 ..) (Final.Keyed.Proof.opensWithin (by norm_num))
    (Final.Once.Proof.afterOne passes.toPasses.setup formed (made := [passes.toPasses.first]) (by simp) ((few_logged (Once.Proof.few_both (short passes) few.1)).mono (fun _ => id) (by norm_num))
      fun h => (asks_logged ..).trans ((Once.Proof.asks_both ..).trans (congrArg (· ++ _) ((asks_bind ..).trans (by simp [Compiler.asks]))))) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact back
end OneSetup
namespace Rooms
open Keyed.Rooms (PublicParameters)
open Indexed.Rooms (Tagged place modes)
variable {pp : PublicParameters}
abbrev Serving (passes : pp.Passes) := Stamps → Provider (Tagged passes.rooms) pp.Weights pp.Safeguard (modes passes.rooms).model.Randomness (pp.room 0).safeguardPart.Randomness
def keyed (passes : pp.Passes) (provider : Serving passes) : Batched 256 pp.Mode pp.Weights pp.Safeguard Asked Unit :=
  batched (modes := modes passes.rooms) (place := place _) passes.rooms.outer (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) provider id (Indexed.Rooms.index passes.rooms (·.1))
    passes.rooms.extractor passes.rooms.safeguardExtractor (AsRun.Rooms.inner passes) turns
abbrev forBatches (pp : PublicParameters) := batchRelation id pp.Valid pp.IsVerdict pp.Admitted
theorem secure (passes : Once.Rooms.Passes pp) {provider : Serving passes.toPasses} {ζ} (opened : ∀ x, Opens (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart) (provider x))
    (complete : ∀ x, let D := passes.rooms.outer.direct x; Completeness (withTags Tag (forBatches pp)).withLinks (directLinked (Paths.held (modes passes.rooms) D) (Paths.Direct.part (D true) (pp.room 0).safeguardPart) (fun m => (pp.room m.1).WellFormed) (provider x) (tagged (place passes.rooms) id)).argument (renewing pp.par.links pp.par.requests turns) 0)
    (hidden : let P := Provider.behind passes.rooms.outer.make provider; ZeroKnowledge (withTags Tag (forBatches pp)).withLinks (directLinked (modes passes.rooms) (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) P (tagged (place passes.rooms) id)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator (modes passes.rooms) _ _ P (tagged (place passes.rooms) id) (AsRun.Rooms.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1) (back : ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ) :
    (keyed passes.toPasses provider).named.Secure (forBatches pp) pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  let rooms := passes.rooms; have formed := passes.formed; let A := rooms.setup 0
  have once := Final.Keyed.Proof.opensOnce A; have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1; let at' (name : pp.Mode) : rooms.Room := name.1
  refine secureAhead (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (β := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) rfl (Once.Rooms.Proof.honest formed) (Once.Proof.fewOnce F A.onceFrame)
    (Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := rooms.fronts 0) · c.1.passes c.2.1 F) (le_min_iff.1 passes.requests.2).2 opened complete
    ⟨oneModel (modes := modes rooms) (model := rooms.extractor) (ε := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) (sample := .done (fun _ => 0, fun _ => [])) (next := fun _ _ => none) (prove := fun _ _ _ _ => .done (place _ (passes.toPasses.first, someTag), CodeToy.Argument.noFiles, none, none)) (once.1 (.done (fun _ => 0, fun _ => []))),
      oneSafeguard (modes := modes rooms) once.2⟩ hidden ⟨Once.Rooms.Proof.fewIndex formed at', (Indexed.Rooms.Proof.counted formed.1 at').2⟩
    (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes rooms) (rooms.outer.direct x)) (place := place rooms) (X := rooms.sealing.held _) (Once.Rooms.Proof.fewHeld formed x))
    (Credit.Only.ruled (Q := Any) ((Credit.Only.each fun i _ => Final.Keyed.Proof.plainIndex (formed.1 i).1 _).seq fun _ _ => trivial)) (fun h name => Indexed.Rooms.Proof.honest formed.1 at' h name name.2) (Final.Keyed.Proof.opensWithin (by norm_num)) ?_ fun q le => ?_
  · rw [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreRooms), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreRooms)]
    exact Final.Once.Proof.afterRooms rooms formed (made := List.finRange _) (by simpa using rooms.few) _ ((few_logged (Once.Proof.few_both (Once.Rooms.Proof.fewIndex formed at') (Once.Proof.fewOnce F _).1)).mono (fun _ => id) (by norm_num))
      fun h => (asks_logged ..).trans ((Once.Proof.asks_both ..).trans (congrArg (· ++ _) ((asks_bind ..).trans ((List.append_nil _).trans (asks_mapM ..)))))
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact back
end Rooms
end KL.Keyed.InBatches
