-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOneCountTop.lean: batches for kits with one count, in the definition of KL/ArchBatch. One key for each room of each kit; a link renews all kits. The errors are those of the single theorem for kits.
Limits. Those at the heads of KL/ArchBatchTop and KL/KeyedOnceTopKits. A batch lies in one total room of one kit. The law's table of places is declared shown, as for rooms. Draws are fresh; no form with draws from keys is stated.
The provider renews the kits one after the other; no program is tied to it. -/
import KL.ArchBatchOneCountBeside
import KL.ArchBatchTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open KL.Keyed.InBatches (Asked OneCount.beside)
open Keyed.SeveralKits (PublicParameters Planner)
open Arch.Kits (Room room)
variable [Lifetime] {copies : ℕ}
namespace Kits
abbrev Placings (copies : ℕ) : Type := ∀ pp : PublicParameters, pp.Passes copies → Placing (room (pp := pp))
/-- Rules to draw from. -/
structure Run {pp : PublicParameters} (passes : pp.Passes copies) where
  count : ℕ
  rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside
abbrev Runs (copies : ℕ) := ∀ (pp : PublicParameters) (passes : pp.Passes copies), Run passes
variable {pp : PublicParameters}
def below (passes : pp.Passes copies) (run : Run passes) : Batched 256 pp.Place pp.Model pp.Safeguards Asked Unit := OneCount.beside (J := passes.beside) run.rules id (fun kit => (passes.each kit).first) passes.standIn
def roomKeys (passes : pp.Passes copies) (run : Run passes) : RoomKeys (below passes run).byKey.argument room :=
  .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun ρ => ⟨ρ.1, Arch.Rooms.home (passes.each ρ.1) ρ.2⟩) (Keyed.InBatches.Kits.zero id) (.refl _) (.refl _)
def keyed (passes : pp.Passes copies) (run : Run passes) (placing : Placing (room (pp := pp))) : BatchedByKey 256 (Room pp) pp.Model pp.Safeguards Request (List (pp.Place × Unit)) Unit :=
  (below passes run).byKey.moved (placing.seats fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (roomKeys passes run)
variable (runs : Runs copies) (placings : Placings copies)
def named (pp : PublicParameters) : BatchedByKey 256 (Room pp) pp.Model pp.Safeguards Request (List (pp.Place × Unit)) Unit :=
  .ifPasses (Keyed.Once.Kits.Passes copies pp) fun passes => keyed passes.toPasses (runs pp passes.toPasses) (placings pp passes.toPasses)
/-- As Rooms.onBatches. -/
def onBatches : (CommitAndProve.Architecture.FromKeyed.claims Arch.Kits.claims).OnBatches where
  Told pp := List (pp.Place × Unit)
  Content _ := _
  room pp ρ l := ∃ passes, (placings pp passes).takes (fun place => (pp.kit place.1).Admitted place.2) ρ l
  shown pp ρ _ l := if passes : pp.Passes copies then (List.range ((placings pp passes).draws ρ l + 1)).map fun r => ((placings pp passes).place ρ l r, ()) else []
  content _ := content
def scheme (planner : Planner) : CommitAndProve.Architecture.WithBatches 256 (onBatches placings) :=
  CommitAndProve.Architecture.FromKeyed.byKeyInBatches _ planner.derive (fun _ _ => ()) (named runs placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) (·.par.turns)
theorem faithful (passes : pp.Passes copies) (run : Run passes) : (roomKeys passes run).Faithful :=
  Keyed.InBatches.OneCount.faithful (Y := Keyed.Beside.outers passes.beside) fun _ _ => Arch.Proof.inKits passes.beside _ _ (by rfl)
/-- At each place the relation of its kit. -/
def relation (pp : PublicParameters) : Relation pp.Place pp.Model pp.Safeguards Asked Unit := Keyed.InBatches.relation id (fun place weights => (pp.kit place.1).Valid place.2 (weights.1 _))
  (fun place weights safeguards => (pp.kit place.1).IsVerdict place.2 (weights.1 _) (safeguards.1 _)) fun place => (pp.kit place.1).Admitted place.2
attribute [local irreducible] OneCount.beside in
theorem below_secure (passes : Keyed.Once.Kits.Passes copies pp) (run : Run passes.toPasses) : let X := below passes.toPasses run; let ε a b := indexedError (a + b)
    X.named.Secure ((relation pp).inBatches (fun place l => (pp.kit place.1).Admitted place.2 (l.map Asked.client)) fun _ _ _ _ => ()) pp.par.requests pp.par.links pp.par.turns 0 ε ε
      (fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1) ∧ X.byKey.simulator.toSimulator.ReadsOnly BatchOf.marked ∧
    X.byKey.batching.SameAtEachPlace X.byKey.extractor Asked.Same ε ∧ X.byKey.batching.SameOnLinks X.byKey.linking X.byKey.extractor Asked.Same ε := by
  let J := passes.beside
  have fewer : J.copies ≤ copies := le_of_eq_of_le (Fin.sum_const (pp.last + 1) (pp.par.links + 1)) passes.few.2
  have e : relation pp = Keyed.InBatches.relation id (Keyed.Beside.Valid J) (Keyed.Beside.IsVerdict J) (Keyed.Beside.Admits J) := by
    unfold relation; congr 1
    · exact funext₂ fun m _ => funext₂ fun _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(passes.each m.1).toAreRooms, v⟩⟩
    · exact funext₃ fun m _ _ => funext₃ fun _ _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(passes.each m.1).toAreRooms, v⟩⟩
  have blind : (below passes.toPasses run).byKey.simulator.toSimulator.ReadsOnly BatchOf.marked := Keyed.InBatches.OneCount.beside_blind (J := J) run.rules id _ _
  have places := Keyed.InBatches.OneCount.beside_places (J := J) run.rules id (fun kit => (passes.each kit).first) passes.toPasses.standIn passes.rooms passes.formed
  refine ⟨?_, blind, places⟩
  rw [e]
  exact Keyed.InBatches.OneCount.beside_secure (J := J) (ζ := (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155) run.rules id (fun kit => (passes.each kit).first) passes.toPasses.standIn passes.rooms passes.formed passes.oneFrame passes.kept passes.few.1
    passes.room (fun _ => ⟨le_rfl, le_rfl⟩) ⟨(passes.each 0).requests.1, passes.turns⟩ (by unfold Final.Beside.keyedError; gcongr)
end Kits
omit [Lifetime] in
set_option linter.unusedSimpArgs false in
open Keyed Keyed.InBatches in
theorem Proof.sameOneCount {K : Keyed.Kits} {Y : K.Outers} {P P' home model safeguards inner inner' count count'} {Room X : Type} (base : DeterministicOracleAlgorithm X) (at' : X → Y.seals.Place → Paths.Indexed Y.Tag)
    {room : Y.seals.Place → Room} {own allows Takes} {placing : Placing room} {other : Arch.Placing room Takes} : let key (name : Y.seals.Place × Fin 42) : Y.seals.Place × ℕ := (name.1, name.2)
    Proof.Same ((OneCount.batched Y P id home (base.bind fun x => .done fun name => at' x (OneCount.wide Y id home name)) model safeguards inner count).byKey.moved (placing.seats allows) (.unnamed (Index := Paths.Indexed Y.Tag) (Seal := Y.Tag × Bytes) own (InBatches.Kits.zero id) (.refl _) (.refl _)))
      ((Y.named P' key (base.bind fun x => .done fun name => at' x name.1) model safeguards inner' count').moved (other.moves allows) (.unnamed (Index := Paths.Indexed Y.Tag) (Seal := Y.Tag × Bytes) (own ·, 0) key (.refl _) (.refl _))) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨heq_of_eq (by
    simp only [BatchedByKey.moved, Named.moved, Moves.argument, Batched.byKey, OneCount.batched, OneCount.argument, AtOnce.counted, Keyed.Kits.Outers.named, CommitKeys.named, CommitKeys.argument, Batching.argument, InBatches.Kits.sealed, InBatches.Kits.ahead,
      Keyed.Kits.Seals.argumentBy, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl), .rfl, .rfl, .rfl, .rfl⟩, .rfl, .rfl,
    heq_of_eq (by simp only [BatchedByKey.moved, Named.moved, Moves.argument, Moves.byKey, Moves.linking, Moves.check, Linking.byKey, Batched.byKey, OneCount.batched, OneCount.argument, OneCount.linking, OneCount.checkOn, Keyed.Kits.Outers.named, CommitKeys.named, CommitKeys.argument, CommitKeys.linking, InBatches.Kits.sealed,
      Keyed.Kits.Seals.argumentBy, Keyed.Kits.Seals.linkingBy, RoomKeys.unnamed, Arch.Placing.moves, asked, Asked.request, Request.below]; rfl), .rfl,
    heq_of_eq (by simp only [BatchedByKey.moved, Named.moved, Moves.argument, Moves.byKey, Moves.linking, Moves.check, Linking.byKey, Batched.byKey, OneCount.batched, OneCount.argument, OneCount.linking, OneCount.checkOn, Keyed.Kits.Outers.named, CommitKeys.named, CommitKeys.argument, CommitKeys.linking, InBatches.Kits.sealed,
      Keyed.Kits.Seals.argumentBy, Keyed.Kits.Seals.linkingBy, RoomKeys.unnamed, Arch.Placing.moves, asked, Asked.request, Request.below]; rfl)⟩
/-- **Batches for kits with one count**, for every planner, all rules and every law of the places. -/
theorem isSecure_forKits (planner : Planner) (runs : Kits.Runs copies) (placings) :
    (Kits.scheme runs placings planner).IsSecure (fun spec par => Keyed.Once.Kits.Passes copies (planner.derive spec par)) 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 := by
  have each (pp : PublicParameters) (passes : Keyed.Once.Kits.Passes copies pp) := let k := Kits.below_secure passes (runs pp passes.toPasses)
    moved (R := Kits.relation pp) (R' := Arch.Kits.relation pp) (placing := placings pp passes.toPasses) (allows := fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (Admits := fun place => (pp.kit place.1).Admitted place.2) (group := fun _ => ())
      (Kits.faithful passes.toPasses (runs pp passes.toPasses)) (fun _ _ _ _ => Arch.Proof.holds_iff) (Batched.byKey_secure k.1) k.2.1 k.2.2
  refine CommitAndProve.Architecture.FromKeyed.byKeyInBatches_isSecure (fun _ _ => BatchedByKey.ifPasses_secure fun passes => ?_) (fun _ _ => BatchedByKey.ifPasses_onLinks fun passes => (each _ passes).2)
    fun _ _ passes => ⟨BatchedByKey.ifPasses_givesKeys (fun p => (Moves.givesKeys _).2 (Keyed.InBatches.OneCount.givesKeys (Y := Keyed.Beside.outers p.beside))) passes, ⟨⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, fun _ => ⟨⟨(0 : Fin _), (0 : Fin _)⟩, rfl⟩⟩,
      (passes.each 0).requests.1.trans passes.turns.1, fun _ => (passes.each 0).requests.1⟩
  simp only [Kits.onBatches, dif_pos passes.toPasses, exists_prop_of_true passes.toPasses]; exact (each _ passes).1
/-- **One client**, as InBatches.oneClient. -/
theorem oneClient_withOneCount {α β ε ζ} (runs : Kits.Runs copies) (placings planner Admits) : let X := Kits.scheme runs placings planner; X.IsSecure Admits α β ε ζ → ∃ spare, (X.alone spare).IsSecure Admits α β ε ζ := fun secure =>
  have k pp : (Kits.named runs placings pp).batching.HasParts := BatchedByKey.ifPasses_hasParts fun _ => Proof.parts ⟨fun π => ⟨⟨π.names, π.safeguardNames, π.batch⟩, (π.client, π.evidence), rfl⟩, ⟨fun _ => ([], [])⟩⟩
  ⟨fun pp => (k pp).2.some, secure.alone _ fun pp => (k pp).1⟩
/-- **Keys and a client's check are those of KL/ArchRequestTop**, also on links. -/
theorem sameVerifier_withOneCount (pp : PublicParameters) (passes : pp.Passes copies) (run placing) (rule : Keyed.Beside.Rule passes.beside) (other) : Proof.Same (Kits.keyed passes run placing) (Arch.Kits.keyed passes rule other) :=
  Proof.sameOneCount (Y := Keyed.Beside.outers passes.beside) _ (fun (made : List (ℕ → Paths.Indexed Tag)) place => made.getD place.1 (fun _ => ⟨someTag, [], fun _ => [], ⟨[], fun _ => []⟩⟩) place.2.1)
/-- **Not empty.** There are runs, and rules for the places under which a room takes each batch that some of its places admit. The check passes by Arch.Top.notEmpty_forKits. -/
theorem notEmpty_withOneCount : Nonempty (Kits.Runs copies) ∧ ∃ placings : Kits.Placings copies, ∀ (pp : PublicParameters) (passes : pp.Passes copies), (placings pp passes).draws = 0 ∧
    ∀ place l, (pp.kit place.1).Admitted place.2 (l.map fun x => Keyed.alone x.score x.below) → (Kits.onBatches placings).room pp (room place) l := by
  choose placings z k using fun (pp : PublicParameters) (passes : pp.Passes copies) => placed (room := room (pp := pp)) (fun ρ => ⟨⟨ρ.1, Arch.Rooms.home (passes.each ρ.1) ρ.2⟩, rfl⟩) fun place => (pp.kit place.1).Admitted place.2
  exact ⟨Keyed.SeveralKits.rulesExist.map fun rule pp passes => ⟨0, fun _ => rule pp passes⟩, placings, fun pp passes => ⟨z pp passes, fun place l y => ⟨passes, k pp passes place l y⟩⟩⟩
end KL.Arch.InBatches
