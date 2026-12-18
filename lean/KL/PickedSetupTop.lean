-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetupTop.lean: the single theorem for one setup whose step 2 hashes by the oracle, with inputs and secrets picked after queries. -/
import KL.PickedSetup
import KL.PickedOnce
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open VerifiableInference.Given Picked
/-- Perfectly complete, with a short indexer, and hiding after each short list of answers. -/
def NamedAfter.Hides {Key Model Safeguards Request Shown : Type} (X : NamedAfter 256 Key Model Safeguards Request Shown) (R : Relation Key Model Safeguards Request Shown) (N links turns n most : ℕ) (ε c : ℝ≥0∞) : Prop :=
  let budget := renewing links N turns; let ζ l t := if t ≤ most then ε + c * stuckAt l else 1
  Coinless n X.argument.index ∧ (Completeness R X.argument (upTo N) 0 ∧ Completeness R.withLinks X.linking.argument budget 0) ∧ ∀ l, l.length ≤ most + 2 * n →
    HidesAt l R X.argument (upTo N) (X.simulator l).toSimulator (ζ l) ∧ HidesAt l R.withLinks X.linking.argument budget (X.simulator l).linked (ζ l)
section
variable {Key Model Safeguards Request Shown : Type} {R : Relation Key Model Safeguards Request Shown} {N links turns n most : ℕ} {ε c : ℝ≥0∞}
theorem NamedAfter.Hides.of_linked {X : NamedAfter 256 Key Model Safeguards Request Shown} (few : N ≤ turns) (plain : Coinless n X.argument.index) (complete : Completeness R.withLinks X.linking.argument (renewing links N turns) 0)
    (hides : ∀ l, l.length ≤ most + 2 * n → HidesAt l R.withLinks X.linking.argument (renewing links N turns) (X.simulator l).linked fun t => if t ≤ most then ε + c * stuckAt l else 1) : X.Hides R N links turns n most ε c := by
  refine ⟨plain, ⟨⟨fun m s => Proof.openExp_up X.linking m s ▸ complete.opens m s, fun m s V Z fair f => ?_⟩, complete⟩, fun l le => ⟨HidesAt.core few (hides l le), hides l le⟩⟩
  refine le_trans ?_ (complete.serves m s (Proof.upStart X.linking V) _ (Proof.fair_up X.linking few fair) f)
  rw [Proof.realExp_up, Proof.PrCoins_map]
  refine prob_mono _ fun out => ?_
  rintro ⟨v, rfl, bad⟩
  exact ⟨_, rfl, fun h => bad (Proof.served_of_up h)⟩
theorem NamedAfter.Hides.ifPasses {Passes keyed} (k : ∀ passes : Passes, NamedAfter.Hides (keyed passes) R N links turns n most ε c) : (NamedAfter.ifPasses Passes keyed).Hides R N links turns n most ε c := by
  unfold NamedAfter.ifPasses; split; · exact k _
  have none := Named.refusing_secure (lam := 256) (R := R) (N := N) (links := links) (turns := turns) (α := 0) (β := 0) (ε := 0) (ζ := 0)
  exact ⟨⟨trivial, fun _ => ⟨_, rfl⟩⟩, ⟨none.core.completeness, none.linked.completeness⟩, fun _ _ => ⟨HidesAt.refused rfl rfl, HidesAt.refused rfl (PMF.pure_map ..)⟩⟩
end
theorem NamedAfter.servesAndHides {C : Claims} {derive} {Digests : C.PublicParameters → Type} {digests} {made : ∀ pp, Digests pp → NamedAfter 256 (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (C.Shown pp)} {requests links turns n most} {ε ζ c : ℝ≥0∞}
    (few : ∀ pp, (digests pp).QueryBound n) (small : ε + c * (1 / 2 ^ 250) ≤ ζ) (each : ∀ spec par d, (made (derive spec par) d).Hides (C.relation _) (requests par) (links par) (turns par) n most ε c) :
    (NamedAfter.scheme derive digests made requests links turns).ServesAndHides (fun pp d => (made pp d).simulator) 0 fun t => if t ≤ most then ζ else 1 := HashedScheme.servesAndHides few small each
/-- The same over any family of inputs. -/
theorem NamedAfter.forAnyInputs {Input : Type} {Key Model Safeguards Request Shown Digests : Input → Type} {digests} {made : ∀ i, Digests i → NamedAfter 256 (Key i) (Model i) (Safeguards i) (Request i) (Shown i)} {R} {N links turns : Input → ℕ} {n most} {ε ζ c : ℝ≥0∞}
    (few : ∀ i, OracleAlgorithm.QueryBound (digests i) n) (small : ε + c * (1 / 2 ^ 250) ≤ ζ) (each : ∀ i d, (made i d).Hides (R i) (N i) (links i) (turns i) n most ε c) :
    let F : Family 256 Key Model Safeguards Request := ⟨Digests, digests, fun i d => (made i d).argument⟩; let L := F.linked fun i d => (made i d).linking; let ζ t := if t ≤ most then ζ else 1
    let core i := upTo (N i); let linked i := renewing (links i) (N i) (turns i)
    (F.Completeness R core 0 ∧ F.ZeroKnowledge R core (fun i d l => ((made i d).simulator l).toSimulator) ζ) ∧ L.Completeness (R · |>.withLinks) linked 0 ∧ L.ZeroKnowledge (R · |>.withLinks) linked (fun i d l => ((made i d).simulator l).linked) ζ := by
  intro F L _ _ _
  have a : F.Brief n := fun i => ⟨few _, fun d => (each i d).1⟩
  have b : L.Brief n := fun i => ⟨few _, fun d => (each i d).1.map _⟩
  exact ⟨⟨Family.completeness a fun i d => (each i d).2.1.1, picked a small fun i d l le => ((each i d).2.2 l le).1⟩, Family.completeness b fun i d => (each i d).2.1.2, picked b small fun i d l le => ((each i d).2.2 l le).2⟩
end CommitAndProve.Preprocessing
namespace KL.Picked.OneSetup
open KL.Klv hiding turns
open KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted Given
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Lifetime (turns)
open Keyed.OneSetup (Planner PublicParameters Rules)
open Keyed.Once (later earlier plainError)
variable [Lifetime] {pp : PublicParameters}
/-- **The simulator of the service**, under these bytes and begun on given answers. -/
def inner : Inner := fun pp passes bytes => Once.OneSetup.innerFrom passes (pp.files.names bytes) bytes.batch.length (pp.files.sealed bytes).onceFrame
open Keyed.OneSetup.Proof Final.Proof in
theorem Proof.hides (bytes) (checked : Checked pp) (rule : Keyed.OneSetup.Rule checked.toPasses) : (keyed bytes inner rule).Hides pp.relation pp.par.requests pp.par.links turns (2 ^ 56) (2 ^ 64) plainError 3 := by
  have formed := checked.formed; have c := Final.Proof.checked checked.accepted; have := Lifetime.least; let passes := checked.toPasses; let Y := pp.files.outerUnder bytes
  have one := (Quiet.indexUnder checked.accepted bytes formed.1 passes.first).map fun made (_ : pp.Key) => made; have once := Quiet.onceUnder bytes formed.2.1
  refine .of_linked passes.requests.2.2 (Once.Coinless.more (Once.aheadPlain (modes := pp.files.modesUnder bytes) (place := id) (Y := Y) ⟨once.few, once.plain⟩ one.plain one.few) (by norm_num)) (Proof.complete bytes inner checked rule) fun l le => ?_
  have hidden := hiddenAt (l := l) (modes := pp.files.modesUnder bytes) (part := pp.files.partUnder bytes) (Fits := fun _ => pp.files.WellFormed) (provider := .behind Y.make (provider bytes rule)) (key := Indexed.OneSetup.Proof.names pp) (Valid := fun _ => pp.files.ValidOutput) (Admits := (pp.files.Admitted ·.1))
    (IsVerdict := fun _ => pp.files.IsVerdict) (budget := budget pp) (turns := turns) (most := later) (tells := fun w s batch => pp.files.kernel.tells (rule.routine w s).tables (w, s) ⟨batch.mode.1, batch.members⟩) (inner := inner pp passes bytes l)
    (Once.Proof.starts fun made => Once.Proof.startsAt made rule.weightsAlone) (by unfold later; omega) (fun w _ => Indexed.OneSetup.Proof.takes w) (fun w s name => Keyed.OneSetup.Proof.told rule w s name.1) fun w s => by
      have some := served passes w
      rw [inner, Once.OneSetup.innerFrom, dif_pos some]
      exact Once.OneSetup.hidesBy (l := l) (setup := passes.setup) formed _ some.choose_spec rule.routine (renews some.choose_spec) w s _ _ _ (by unfold earlier; omega)
  refine HidesAt.upTo (Once.aheadAt (modes := pp.files.modesUnder bytes) (place := id) (Y := Y) (Valid := fun _ => pp.files.ValidOutput) (IsVerdict := fun _ => pp.files.IsVerdict) (Admits := pp.files.Admitted) (Valid' := fun _ => pp.files.ValidOutput) (IsVerdict' := fun _ => pp.files.IsVerdict) (Admits' := (pp.files.Admitted ·.1))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) once.few (Once.Proof.fewPastesBy (x := pp.files.names bytes) · c.1.passes c.2.1 formed.2.1) hidden
    ⟨one.few, fun mode own model safeguard proof => ?_⟩ (each := 4 + (2 ^ 49 + 4 + 2 ^ 47))) fun q le => ?_
  · exact Indexed.Proof.fewPasted (modes := pp.files.modesUnder bytes) (place := id) (X := pp.files.sealingUnder bytes) (Once.Proof.fewPasteAt (x := pp.files.names bytes) c.1.passes c.2.1 formed.1 _) ..
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * (15 * 2 ^ 46) := Nat.mul_le_mul_left _ (by norm_num); unfold later; omega)]
  exact Once.sumsAt passes.links.2.2 (Lifetime.tiers _)
theorem Proof.few {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (pp) : (digests sealer pp).asExperimentStep.toCommitAndProve.QueryBound (2 ^ 56) :=
  (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((Proof.tested sealer pp).mono (fun _ => id) (by omega)).queryBound
/-- **The single theorem for one setup, with all picks after queries**, for every planner, short sealer and rules. -/
theorem isPreprocessingArgument (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (rules : Rules) : let X := scheme inner planner sealer rules; let ε a b := pickedError (asks + 144) (a + b)
    X.IsSecure (fun pp d => (named inner rules pp d).simulator) (fun spec par => Admitted sealer (X.derive spec par)) (fun pp d => (named inner rules pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  ⟨givesKeys inner planner sealer rules, isSound inner planner few sealer rules, NamedAfter.servesAndHides (Proof.few few sealer) Once.plainError_le fun _ _ _ => .ifPasses fun takes => Proof.hides _ takes.1 _⟩
/-- **Completeness and zero knowledge**, where the adversary picks public parameters and sealer from any family; beside soundForAnyInputs. -/
theorem hidesForAnyInputs {Input : Type} (pp : Input → PublicParameters) {asks} (few : asks ≤ 2 ^ 32) (sealer : Input → Sealer asks) (rules : Rules) : let made i := named inner rules (pp i); let R i := (pp i).relation
    let F : Family 256 (pp · |>.Key) (pp · |>.files.Weights) (pp · |>.files.Safeguard) fun _ => Request := ⟨fun _ => Seal × Bool, fun i => (digests (sealer i) (pp i)).asExperimentStep.toCommitAndProve, fun i d => (made i d).argument⟩
    let L := F.linked fun i d => (made i d).linking; let core i := upTo (pp i).par.requests; let linked i := renewing (pp i).par.links (pp i).par.requests turns
    let ζ queries := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1
    (F.Completeness R core 0 ∧ F.ZeroKnowledge R core (fun i d l => ((made i d).simulator l).toSimulator) ζ) ∧ L.Completeness (R · |>.withLinks) linked 0 ∧ L.ZeroKnowledge (R · |>.withLinks) linked (fun i d l => ((made i d).simulator l).linked) ζ :=
  NamedAfter.forAnyInputs (fun i => Proof.few few (sealer i) (pp i)) Once.plainError_le fun _ _ => .ifPasses fun takes => Proof.hides _ takes.1 _
end KL.Picked.OneSetup
