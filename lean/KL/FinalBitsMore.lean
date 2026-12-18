-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsMore.lean: lemmas in the older game of a service (KL/FinalOlder). For the provider that hands out bits, seals that are shown, notes for the refused, shapes in kits, and groups of kits beside common roots. -/
import KL.FinalBitsAlike
import KL.FinalOnceSeals
import KL.FinalOnceKitsMore
import KL.FinalShapesGroupOnce
import KL.FinalTwinOnce
noncomputable section
open scoped ENNReal Classical
/-- In bits, with the price of the openings. -/
theorem Lifetime.bitsWithBits [Lifetime] : let error hashes := error hashes + turns / 2 ^ 166
    (turns = 2 ^ 22 → error (2 ^ 51 + 5 * 2 ^ 47) ≤ 1 / 2 ^ 132 ∧ error (2 ^ 48 + 5 * 2 ^ 47) ≤ 1 / 2 ^ 134) ∧ (turns ≤ 20400000 → error (2 ^ 51 + 5 * 2 ^ 47) ≤ 1 / 2 ^ 128) ∧ (turns ≤ 35600000 → error (2 ^ 48 + 5 * 2 ^ 47) ≤ 1 / 2 ^ 128) ∧
    (turns ≤ 17476 * 19065 → error (2 ^ 51 + 5 * 2 ^ 47) ≤ 1 / 2 ^ 119 ∧ error (2 ^ 48 + 5 * 2 ^ 47) ≤ 1 / 2 ^ 121) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  all_goals simp only [error]; grw [h]; over_turns
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside}
theorem Bits.Proof.telling {I : Interface} {X Y : Type} (d : DeterministicOracleAlgorithm Y) {piece : I.Part → ℕ → Option X} {seat} : (Recast.telling I d).Leaves piece seat := ⟨fun _ _ _ => ⟨trivial, fun _ => rfl⟩, fun _ _ => rfl⟩
namespace Once
variable [Lifetime] (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard weights} (routine : Routine setup provider.plans safeguard weights)
include samePlans
/-- **5 with bits, where all seals and tags are shown at the start.** -/
theorem zeroKnowledgeWithBits_sealsShown :
    (let shown := Recast.telling (keyedBatches setup.Places) (allSeals setup.indexing setup.outer.make);
      ZeroKnowledgeBy ((standIn.opensBehind formed.1 setup.stamping fun _ => id).recast (R := shown) (telling _)).simulator (Service.handsBits (((provider.onceAlone routine).recast shown).underRule endRule)) (provider.bitsLeak safeguard weights)
        { provider.limits with queries := 2 ^ 64 - 2 ^ 49 } (keyedHidingError setup + 1 / 2 ^ 151)) ∧
    ∀ budget, provider.Renews budget → let shown := Recast.telling (keyedTurns setup.Places) (allSeals setup.indexing setup.outer.make)
      ZeroKnowledgeBy ((standIn.opensWithLinksBehind formed.1 setup.stamping (fun _ => id) budget).recast (R := shown) (telling _)).simulator (Service.handsBitsInTurns (((provider.onceRenewing routine budget).recast shown).underRule endRule))
        (provider.bitsLeakWithLinks safeguard weights) { provider.limitsWithLinks with queries := 2 ^ 64 - 2 ^ 49 } (keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166) :=
  have k := zeroKnowledge_sealsShown formed standIn provider samePlans routine
  ⟨(hides _ (fineAlone provider safeguard weights) k.1 ⟨(fewAlone provider).1, Nat.sub_le .., (fewAlone provider).2.2⟩ _).mono' (add_le_add le_rfl (priceAlone provider)),
    fun budget renews => hides _ (fineLinked provider safeguard weights) (k.2 budget renews) ⟨turns.1, Nat.sub_le .., turns.2.2⟩ _⟩
/-- **The check without texts.** A verifier with no request of its own may ask for the openings of all slots: of each batch it learns the places and the shown bits of the slots that it asks for, and nothing of the texts beyond these. -/
theorem checkWithoutTexts_hides : let bits places members slot := (provider.shownVerdicts safeguard weights places members)[slot]?
    (ZeroKnowledgeBy (standIn.bitsSimulator formed) (provider.onceService routine).handsBits (provider.bitsLeak safeguard weights) provider.limits (keyedHidingError setup + 1 / 2 ^ 151) ∧
      ∀ batch, batch.corrupted = [] → provider.bitsLeak safeguard weights batch = PMF.pure ((([], []), fun _ => none), bits batch.mode batch.members)) ∧
    ∀ budget, provider.Renews budget → ZeroKnowledgeBy (standIn.bitsSimulatorWithLinks formed budget) (provider.onceServiceWithLinks routine budget).handsBitsInTurns (provider.bitsLeakWithLinks safeguard weights) provider.limitsWithLinks
        (keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166) ∧
      ∀ batch, batch.corrupted = [] → provider.bitsLeakWithLinks safeguard weights batch = PMF.pure ((([], batch.mode.map fun _ => ([], [])), fun _ => none), fun slot => batch.mode.map (bits · batch.members slot)) := by
  have k := servesWithBits formed standIn provider samePlans safeguard weights routine
  refine ⟨⟨k.1.2, fun b e => ?_⟩, fun budget renews => ⟨(k.2 budget renews).2, fun b e => ?_⟩⟩
  · simp only [Provider.bitsLeak, bitsLeak, Provider.leakWithBits, PMF.pure_map, Provider.scores, Provider.numbers, e, nobody e, List.map_nil, servedSlots, Option.elim, List.zip_nil_left, List.filter_nil, List.not_mem_nil, if_false]
  obtain ⟨_ | m, l⟩ := b <;> simp only [Provider.bitsLeakWithLinks, bitsLeak, Provider.leakWithLinks, PMF.pure_map, Provider.scores, Provider.numbers, e, nobody e, List.map_nil, servedSlots, Option.elim, Option.map, List.zip_nil_left, List.filter_nil, List.not_mem_nil, if_false] <;> rfl
end Once
/-- **A client without a proof gets no opening**, on one copy and with links. -/
theorem refusedGetsNoOpening {M P F : Type} : (∀ (below : ServiceView (alone M P F)) view, Bits.Shows () openingAt seatOf below view → ∀ shown ∈ view.batches, ∀ own ∈ shown.2.2, own.2.1.2 = none → own.2.2 = none) ∧
    ∀ (below : ServiceView (inTurns M P F)) view, Bits.Shows () openingAt seatInTurn below view → ∀ shown ∈ view.batches, ∀ own ∈ shown.2.2, fileInTurn own.2.1 = none → own.2.2 = none := by
  refine ⟨?_, ?_⟩ <;> rintro below view ⟨-, all, -, made, -⟩ shown m own o e <;> rw [made] at m <;> obtain ⟨i, u⟩ := List.mem_iff_getElem?.1 m <;> rw [List.getElem?_zipWith] at u <;>
    split at u <;> cases u <;> obtain ⟨⟨_, x⟩, -, rfl⟩ := List.mem_map.1 o
  · obtain ⟨_, _ | _⟩ := x; exacts [rfl, nomatch e]
  · obtain _ | ⟨_, _ | _⟩ := x; exacts [rfl, rfl, nomatch e]
/-- A client without a proof gets a note in the place of its file, and no opening. -/
def refusingWithBits (Places : Type) : Recast ((keyedBatches Places).withBits SlotOpening) Places (List ProofFiles) (keyedBatches Places).BatchFile :=
  ⟨Unit, fun _ _ => pure (), fun files _ => files, fun _ => id, id, fun _ _ => rfl, fun _ places file => do let noted ← (refusing Places).file () places file; pure (noted.1, Prod.map noted.2 id), fun _ => id⟩
/-- **4 and 5 with bits and such notes**, on one copy: beside the notes all is as without them, and the adversary has 2^15 queries less. A note alone is rejected (notesForTheRefused). -/
theorem Once.notesWithBits (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard weights} (routine : Routine setup provider.plans safeguard weights) :
    let notes := refusingWithBits setup.Places; let service := ((provider.onceAlone routine).handsBits.recast notes).underRule endRule
    (HoldsInEveryRun service provider.limits fun hash view => ∃ served, (provider.Accepted safeguard weights hash served ∧ ∃ below, provider.OnceServed safeguard weights hash below ∧ Bits.Shows () openingAt seatOf below served) ∧ view = notes.view (endRule.on hash) served) ∧
    ZeroKnowledgeBy (notes.simulator (standIn.bitsSimulator formed)) service (provider.bitsLeak safeguard weights) { provider.limits with queries := 2 ^ 64 - 2 ^ 15 } (keyedHidingError setup + 1 / 2 ^ 151) := by
  refine ⟨fun run h view seen => ?_, fun run => ?_⟩
  · have k := Recast.holds (R := refusingWithBits setup.Places) (admits := provider.limits.admits) (G := fun _ _ => True) (fun _ _ _ => id) (fun _ _ _ _ => trivial)
      (holds (ask := ()) (piece := openingAt) (seat := seatOf) ((fewAlone provider).1.trans (fewAlone provider).2.2) (Proof.servesAlone formed provider routine) (2 ^ 64))
    refine Compiler.Proof.underRule_of_found (property := fun h v => ∀ hash, endRule.on hash = h → ∃ u, (provider.Accepted safeguard weights hash u ∧ ∃ below, provider.OnceServed safeguard weights hash below ∧ Bits.Shows () openingAt seatOf below u) ∧ v = (refusingWithBits setup.Places).view h u)
      (fun run h v seen finds hash e => let ⟨u, ⟨⟨w, a, c⟩, _⟩, b⟩ := k run h v seen; ⟨u, ⟨takenAlone _ w u (a finds hash e) c, w, a finds hash e, c⟩, b⟩) (fun _ _ log y hash e => ?_) run h view seen h rfl
    obtain ⟨u, a, rfl⟩ := y hash e; exact ⟨{ u with queryLog := log }, a, rfl⟩
  have few : provider.batchLimit ≤ 2 ^ 15 := min_le_right ..
  have d := (hides (standIn.opensBehind formed.1 setup.stamping fun _ => id) (fineAlone provider safeguard weights) (Proof.hidesAlone formed provider standIn samePlans routine) (fewAlone provider) (2 ^ 64)).mono' (add_le_add le_rfl (priceAlone provider))
  have k := Recast.hides (R := refusingWithBits setup.Places) (limits := { provider.limits with queries := 2 ^ 64 - 2 ^ 15 }) (admits := provider.limits.admits) (a := 0) (b := 1) (fun _ _ _ => id) (fun _ _ => rfl)
    ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩ fun run => d ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono (show 2 ^ 64 - 2 ^ 15 + provider.batchLimit * 1 + 0 ≤ 2 ^ 64 by omega) le_rfl, run.few⟩
  exact (k.underRule endRule_rare run).imp_left (·.trans ((add_right_comm ..).trans_le (add_le_add (Proof.aloneSmall provider le_rfl le_rfl (by norm_num)) le_rfl)))
/-- **For rooms.** -/
theorem Rooms.Once.zeroKnowledgeWithBits_sealsShown [Lifetime] (formed : rooms.FormedOnce) (provider : rooms.Provider) (other : rooms.Staff) (same : other.plans = provider.plans) {budget} (renews : provider.Renews budget) {safeguard weights}
    (routine : Routine provider.toStaff safeguard weights) (picks : provider.PicksBy routine) : let shown := Recast.telling rooms.keyedInterface (allSeals rooms.indexing rooms.outer.make)
    ZeroKnowledgeBy ((other.opensBehind formed.1 rooms.stamping (fun _ => id) budget).recast (R := shown) (telling _)).simulator (Service.handsBitsInTurns (((provider.onceRenewing routine budget).recast shown).underRule endRule)) (provider.bitsLeak safeguard weights)
      { provider.limits with queries := 2 ^ 64 - 2 ^ 54 } (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166) :=
  hides _ fineRooms (zeroKnowledge_sealsShown provider routine picks budget formed other same renews) ⟨turns.1, Nat.sub_le .., turns.2.2⟩ _
open Beside in
/-- **The class of shapes in kits** (a lone setup is one kit with one room). -/
theorem Beside.shapesLookAlikeWithBits [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) (one : Sets.OneFrame J.sets) {depth dial} (isClass : ((J.sets 0).files 0).layout.lineup = .menu depth dial) (unfixed : ((J.sets 0).setup 0).Unfixed 0) :
    Listed ((J.sets 0).setup 0) depth dial ∧ (Sets.OneModel J.sets ∧ ∀ weights : (J.sets 0).Weights, ∃ all : J.Weights, all.1 0 = weights) ∧
    ∀ (others others' : J.Others) (x x' : J.Secrets) (routines : Routines (J := J.runBy others) x) (routines' : Routines (J := J.runBy others') x'), routines.Fit ∧ routines'.Fit → let limits := { J.limits with parts := 0 }
      let service := Service.handsBitsInTurns routines.onceService; let service' := Service.handsBitsInTurns routines'.onceService; let error := J.onceError + Lifetime.turns / 2 ^ 166
      AlikeWithBits (I := J.keyedInterface.withBits SlotOpening) service service' (bitsLeak (J := J.runBy others) x) (bitsLeak (J := J.runBy others') x') J.limits (error + error) ∧
      (AsAsked others ∧ AsAsked others' → AlikeToWatchers (I := J.keyedInterface.withBits SlotOpening) service service' limits limits (error + error)) :=
  have k := shapesLookAlike room standIn one isClass unfixed
  ⟨k.1, k.2.1, fun _ _ _ _ _ _ fit => routinesLookAlikeWithBits formed room standIn fit⟩
namespace Group
variable {G : Group} [Lifetime] (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0))
include yes
/-- **4 and 5 with bits for a group of kits beside common roots**, behind klo group's yeses (servesBesideRootsOnce). -/
theorem servesBesideRootsWithBits : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → let Common (safeguard : ∀ kit, (G.sets kit).Safeguard) := ∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1
      (∃ safeguard, Common safeguard) ∧ ∀ (weights : (G.sets 0).Weights) safeguard, Common safeguard → ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Ring.Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets),
      let Serves service error := ServesWithBits (I := J.onceInterface) () openingAt seatInTurn service J.circle.limits (Ring.OnceServed x :) (Ring.Accepted x :) (Ring.bitsSimulator standIn formed :) (Ring.bitsLeak x :) (error + Lifetime.turns / 2 ^ 166)
      (∀ rules : Ring.Rules x, Serves rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Ring.Rules x) keys, Serves (Ring.onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) := by
  obtain ⟨staff, alike, tie, same, is, a, b⟩ := servesBesideRootsOnce yes formed
  refine ⟨staff, alike, tie, same, is, a, fun some => ?_⟩
  obtain ⟨T, y, k⟩ := b some
  exact ⟨T, y, fun o x => ⟨fun rules => serves (Ring.opensOnce (J := (G.ring staff alike tie same).taking T) formed y) (fineRing x) (takenRing (x := x)) ((k o x).1 rules) turns, fun n rules keys => serves (Ring.opensOnce (J := (G.ring staff alike tie same).taking T) formed y) (fineRing x) (takenRing (x := x)) ((k o x).2 n rules keys) turns⟩⟩
include formed in
/-- **The class of shapes beside common roots.** -/
theorem shapesLookAlikeWithBits (level : yes.rooted.Level) (apart : G.Apart) {depth dial} (isClass : ((G.sets 0).files 0).layout.lineup = .menu depth dial) (unfixed : ((G.sets 0).setup 0).Unfixed 0) :
    Listed ((G.sets 0).setup 0) depth dial ∧ ∃ staff alike tie same, G.Runs staff tie ∧
    let J := G.ring staff alike tie same; let limits := { J.circle.limits with parts := 0 }
    (∀ weights : (G.sets 0).Weights, ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Ring.Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1) ∧
    ∀ (other other' : J.Other) (x : (J.runBy other).circle.Secrets) (x' : (J.runBy other').circle.Secrets) (rules : Ring.Rules x) (rules' : Ring.Rules x'),
      let service := Service.handsBitsInTurns rules.onceService; let service' := Service.handsBitsInTurns rules'.onceService; let error := J.error + Lifetime.turns / 2 ^ 166
      AlikeWithBits (I := J.onceInterface.withBits SlotOpening) service service' (Ring.bitsLeak x :) (Ring.bitsLeak x' :) J.circle.limits (error + error) ∧
      ((∀ kit, ((J.runBy other).site kit).AsAsked ∧ ((J.runBy other').site kit).AsAsked) → AlikeToWatchers (I := J.onceInterface.withBits SlotOpening) service service' limits limits (error + error)) := by
  obtain ⟨staff, alike, tie, same, is, a, b⟩ := servesBesideRootsWithBits yes formed
  obtain ⟨⟨g, common⟩, all⟩ := a level apart; obtain ⟨T, y, k⟩ := b (.inl level)
  refine ⟨(shapesLookAlikeOnce yes formed level apart isClass unfixed).1, staff, alike, tie, same, is, fun w => let ⟨o, x, u, v⟩ := all w g common; ⟨o, x, u, fun i => (v i).1⟩, fun o o' x x' r r' => ?_⟩
  have c := alikeOf ((k o x).1 r).2 ((k o' x').1 r').2
  exact ⟨c, fun asked => watched c fun b b' e e' m => have u := Proof.unheard (asked · |>.1) x.own b e; have v := Proof.unheard (asked · |>.2) x'.own b' e'
    unheard (leak := (Circle.leak x :)) (leak' := (Circle.leak x' :)) u (v.trans (by rw [m]; rfl)) (by cases b.mode.2 <;> rfl)⟩
end Group
end KL.Final
