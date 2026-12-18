-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRoomsTop.lean: the single theorem for rooms whose step 2 hashes by the oracle, with inputs and secrets picked after queries. -/
import KL.PickedRooms
import KL.PickedSetupTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Picked.Rooms
open KL.Klv hiding turns
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Lifetime (turns)
open Keyed.Rooms (Planner PublicParameters)
open Indexed.Rooms (Tagged place)
open Picked.Kits (modes part)
open Keyed.Once (later earlier plainError)
variable [Lifetime] {pp : PublicParameters}
/-- **The simulator of the service**, under these bytes and begun on given answers. -/
def inner : Inner := fun pp passes bytes l => let rooms := passes.rooms
  if some : Nonempty pp.Weights then Once.Rooms.innerBelow (passes.staff some) (rooms.outerUnder bytes).make (fun made => rooms.namesTagged (rooms.stamped bytes made)) l else Keyed.OneSetup.idle
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem Proof.hides (checked : Checked pp) (bytes : checked.toPasses.rooms.Seal) (rule : checked.toPasses.Rule) : (keyed checked.toPasses bytes inner rule).Hides pp.relation pp.par.requests pp.par.links turns (2 ^ 56) (2 ^ 64) plainError 3 := by
  let passes := checked.toPasses; let rooms := passes.rooms; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := checked.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes bytes rule; let Y : Paths.Outer (Indexed.paired (modes bytes) (place _)) := rooms.outerUnder bytes; let Fits (m : Tagged rooms) := (pp.room m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged rooms × ℕ := (place rooms ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat := Proof.flat passes; let Admitted := pp.Admitted
  have one := Proof.quietIndex bytes formed fun name : pp.Key => name.1.1; have once := Kits.quietMake bytes formed
  refine .of_linked (le_min_iff.1 passes.requests.2).2 (Once.Coinless.more (Once.aheadPlain (modes := modes bytes) (place := place rooms) (Y := Y) ⟨once.few, once.plain⟩ one.plain one.few) (by norm_num)) (Proof.complete inner checked bytes rule) fun l le => ?_
  have e some x : P x = provider bytes (rule some) x := dif_pos some
  have e' some : inner pp passes bytes l = _ := dif_pos some
  have renews some : (passes.staff some).Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ Proof.starts bytes (rule ⟨w⟩) x : Starts (P x)) w
  let own w s := Rooms.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareUnder (rooms.stamped bytes x) budget (w, s) := by rw [e ⟨w⟩]; exact Proof.service bytes (rule ⟨w⟩) x w s budget
  have fit w s (m : Tagged rooms) l (k : Admitted (flat m) l) := Rooms.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Keyed.Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  let A := rooms.setup 0
  have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1
  have hidden := hiddenAt (l := l) (modes := modes bytes) (part := part bytes) (provider := .behind Y.make P) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) (most := later) (inner := inner pp passes bytes l)
    (tells := fun w s => (own w s).tagged.best.tells (w, s)) (Once.Proof.starts begins) (by unfold later; omega) takes
    (fun w s name request v ok => (Indexed.Rooms.Proof.told (own w s) name.1.1 name.2 (fit w s (names name).1 _ ok) v.1.2).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked).2) fun w s => by
      rw [e' ⟨w⟩]
      exact Once.Rooms.hidesBy (l := l) formed (own w s) (passes.staff ⟨w⟩) rfl (renews ⟨w⟩) once.few.queryBound _ ((funext (service · w s) ▸ Mix.real_within (fun x => (P x).service w s) budget : Mix.Real _ _ fun x => (own w s).bareUnder (rooms.stamped bytes x) budget (w, s))) (by unfold earlier; omega)
  refine HidesAt.upTo (Once.aheadAt (modes := modes bytes) (place := place rooms) (Y := Y) (part := part bytes) (provider := P) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) once.few (Once.Proof.fewPastesBy (x := A.names (bytes.at 0)) (n := (bytes.batch 0).length) · c.1.passes c.2.1 F) hidden
    ⟨one.few, Indexed.Proof.fewPasted (modes := modes bytes) (place := place rooms) (X := Y.inner) (Kits.fewPaste bytes formed)⟩) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega)]
  exact Once.sumsAt passes.links.2 (.inr rfl)
theorem Proof.few {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (pp) : (digests sealer pp).asExperimentStep.toCommitAndProve.QueryBound (2 ^ 56) :=
  (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((Proof.tested sealer pp).mono (fun _ => id) (by omega)).queryBound
/-- **The single theorem for rooms, with all picks after queries**, for every planner, short sealer and rule. -/
theorem isPreprocessingArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rule : Keyed.Rooms.Rule) : let ε a b := pickedError (asks + 4484) (a + b)
    (scheme inner planner sealer rule).IsSecure (fun pp d => (named inner rule pp d).simulator) (fun spec par => Admitted sealer (planner.derive spec par)) (fun pp d => (named inner rule pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  ⟨givesKeys inner planner sealer rule, isSound inner planner few sealer rule, NamedAfter.servesAndHides (Proof.few few sealer) Once.plainError_le fun _ _ _ => .ifPasses fun takes => Proof.hides takes.toChecked _ _⟩
/-- **Completeness and zero knowledge**, where the adversary picks public parameters and sealer from any family; beside soundForAnyInputs. -/
theorem hidesForAnyInputs {Input : Type} (pp : Input → PublicParameters) {asks} (few : asks ≤ 2 ^ 32) (sealer : Input → Sealer asks) (rule : Keyed.Rooms.Rule) : let made i := named inner rule (pp i); let R i := (pp i).relation
    let F : Family 256 (pp · |>.Key) (pp · |>.Weights) (pp · |>.Safeguard) fun _ => Request := ⟨(Digests <| pp ·), fun i => (digests (sealer i) (pp i)).asExperimentStep.toCommitAndProve, fun i d => (made i d).argument⟩
    let L := F.linked fun i d => (made i d).linking; let core i := upTo (pp i).par.requests; let linked i := renewing (pp i).par.links (pp i).par.requests turns
    let ζ queries := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1
    (F.Completeness R core 0 ∧ F.ZeroKnowledge R core (fun i d l => ((made i d).simulator l).toSimulator) ζ) ∧ L.Completeness (R · |>.withLinks) linked 0 ∧ L.ZeroKnowledge (R · |>.withLinks) linked (fun i d l => ((made i d).simulator l).linked) ζ :=
  NamedAfter.forAnyInputs (fun i => Proof.few few (sealer i) (pp i)) Once.plainError_le fun _ _ => .ifPasses fun takes => Proof.hides takes.toChecked _ _
end KL.Picked.Rooms
