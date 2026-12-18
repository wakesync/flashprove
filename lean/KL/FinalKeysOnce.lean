-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysOnce.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 for one copy of the weights under the safeguards of several kits, under keys for batches and one-time files, without and with links. -/
import KL.KeysOnce
import KL.FinalKeysLinked
noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference ENNReal in
theorem KL.Band.Lends.marked {p} [Big p] {B : Band p} (lends : B.Lends) {R : B.Links} {admits : B.Admits} {w b n start : ℕ} {g ε : ℝ≥0∞} (r : ∀ k, (B.C k).Steady w b n g ε) (firm : B.model.Firm w start ε ∧ ∀ k, (B.guard k).Firm w start ε) (firm' : R.Firm w start ε)
    {x : B.model.Root × ∀ k, (B.guard k).Root} (met : ∀ k m l, admits k m l → (B.C k).Met (B.mix k (x.1, x.2 k)) m l) (lend : R.Lend) {budget n' q a} :
    HoldsInEveryRun ((R.keys admits fun k => (B.C k).real).service budget x) (Limits.withLinks ⟨(B.real admits).admits, n', q, a⟩) fun h u => (SearchesFind h → (B.real admits).ShowsLinked x h budget (fun y m requests files =>
      (B.C m.1).WroteBeside (B.mix m.1 (x.1, x.2 m.1)) h (y.shown.1, (y.shown.2.2 m.1).1) (y.shown.2.1.2.1, (y.shown.2.2 m.1).2.1) m.2 requests files ∧ ((files 0).1.weights.head? = some 1 ∨ Keys.On y.shown.2 m.1 (files 0).1)) u) ∧
    ∀ turn m file own more, u.batches[turn]? = some (some m, some (.inl file), own :: more) → (u.linkBefore turn).isSome → file.1.weights.head? = some 1 := by
  refine HoldsInEveryRun.both (Keys.Links.served (K := B.real admits) ⟨⟨fun _ => trivial, fun _ _ => trivial⟩, fun _ _ _ => trivial⟩ fun h first y ⟨k, m⟩ t l finds z now full ok =>
    ⟨lends.wroteLinked r firm firm' met lend finds z now full ok, ?_⟩) (Keys.Links.marked (K := B.real admits) budget fun _ _ _ _ _ => rfl)
  have on := (B.real admits).files_on x h y ⟨k, m⟩ t l
  obtain rfl | ⟨-, ⟨f, -, e⟩, -⟩ := now; · exact .inr ⟨congrArg Prod.snd on.1, on.2⟩
  refine .inl ((congrArg (·.2.1.head?) on.1).symm.trans ?_)
  simp only [Keys.Kept.shown, Keys.posted, e, Keys.Store.Renewal.relinked, evaluate_bind, evaluate_pure]
  exact Committed.release_mark _ _ fun _ _ _ => rfl
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
abbrev taggedTurns : Interface := (taggedFace sets).withLinks (Posts (last := last))
/-- What the indexes add behind the first step, on one copy and with links. -/
abbrev stamped := Recast.behind (stamping sets) (fun m => ⟨m.1, ((sets m.1).named m.2).1⟩) (fun f x => (f.2.1, x.2)) (fun _ => rfl) fun _ => id
abbrev stampedLinked := Recast.behind (fun made => (stamping sets made).withLinks (Posts (last := last))) (Option.map fun m => ⟨m.1, ((sets m.1).named m.2).1⟩) (fun | some (.inl f) => fun x => (f.2.1, x.2) | _ => id) (fun _ => rfl) fun _ => id
variable {sets}
namespace Keeper
variable (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets) (hash : Hash)
def serviceAt (tags : Sides (last := last) → Bytes) : Service (taggedFace sets) := ((keeper.bandAt tags).real fun _ _ _ => True).service (weights, safeguards)
def linkedAt (tags : Sides (last := last) → Bytes) : Service (taggedTurns sets) := ((keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).real).service budget (weights, safeguards)
/-- **The service under keys** first makes the indexes of all one-time programs. Its provers hash the tags, and its files get the openings and the packed seals. -/
def onceService : Service (keyedInterface sets) := Service.underRule endRule <| routed (I := keyedAsRun sets) (keeper.route safeguards weights) (Service.grading (I := keyedAsRun sets)
  (Service.recast (stamped sets) (.after (making sets).asExperimentStep fun made => keeper.serviceAt safeguards weights ((indexes sets).tags made)) :) (keeper.scores weights))
def onceServiceLinked : Service (keyedLinked sets) := Service.underRule endRule <| routed (I := keyedTurnsAsRun sets) (keeper.routeLinked safeguards weights) (Service.grading (I := keyedTurnsAsRun sets)
  (Service.recast (stampedLinked sets) (.after (making sets).asExperimentStep fun made => keeper.linkedAt budget safeguards weights ((indexes sets).tags made)) :) (keeper.scoresLinked weights))
/-- As KeyedServed and KeyedServedLinked, by the checks that also take the one-time files under keys. -/
def OnceServed (asked : ServiceView (keyedInterface sets)) : Prop := let view := asRun asked
  (∀ shown ∈ asked.batches, keeper.standsFor shown.2.1.1 = shown.1) ∧ (∀ kit, Final.Provider.Opens (setup := (sets kit).setup 0) (safeguards kit) (weights.1 kit) hash (view.commitment, (view.published.2 kit).1)) ∧
  ∀ index kit places file packages, view.batches[index]? = some (⟨kit, places⟩, file, packages) → { file.2.1 with batch := [], client := [] } = firstOf view.published kit ∧
    keeper.Proves safeguards weights hash kit view.commitment (firstOf view.published kit) (places, file, packages) fun part => (index, (), part) ∈ view.parts
def OnceServedLinked (asked : ServiceView (keyedLinked sets)) : Prop := let view := asRun asked
  (∀ shown ∈ asked.batches, shown.2.1.1.map keeper.standsFor = shown.1) ∧ (∀ kit, Final.Provider.Opens (setup := (sets kit).setup 0) (safeguards kit) (weights.1 kit) hash (view.commitment, (view.published.2 kit).1)) ∧ view.ServedWithin budget ∧
  (∀ turn places file own more, view.batches[turn]? = some (some places, some (.inl file), own :: more) → Keys.On ((view.linkBefore turn).getD view.published) places.1 file.2.1) ∧
  ∀ index kit places file packages, view.withoutLinks.batches[index]? = some (⟨kit, places⟩, file, packages) →
    keeper.Proves safeguards weights hash kit view.commitment (firstOf view.published kit) (places, file, packages) fun part => (index, (), part) ∈ view.withoutLinks.parts
def simulatorAt (tags : Sides (last := last) → Bytes) : ServiceSimulator (taggedFace sets) (List Bool × List ℕ) (List ℕ) := ServiceSimulator.extend (I := taggedFace sets) ((keeper.bandAt tags).shade fun _ _ _ => True).simulator (Star.same _).remembering
def simulatorLinkedAt (tags : Sides (last := last) → Bytes) : ServiceSimulator (taggedTurns sets) (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  ServiceSimulator.extend (I := taggedTurns sets) (((keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).shade).simulator budget) (Star.same _).remembering
/-- **The simulators** know no secret. They draw the tags, lay them, and add the same on their own answers. -/
def onceSimulator : ServiceSimulator (keyedInterface sets) (Places sets × List (Option ℕ) × List Bool × List ℕ) (List ℕ) :=
  routedSimulator (I := keyedAsRun sets) (ServiceSimulator.grading (I := keyedAsRun sets) ((stamped sets).simulator ((indexes sets).simulator id keeper.simulatorAt)) carrier)
def onceSimulatorLinked : ServiceSimulator (keyedLinked sets) (Option (Places sets) × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := keyedTurnsAsRun sets) (ServiceSimulator.grading (I := keyedTurnsAsRun sets) ((stampedLinked sets).simulator ((indexes sets).simulator id (keeper.simulatorLinkedAt budget)) :) carrierLinked)
end Keeper

/-! ## Proofs -/

namespace Proof
variable (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets) (formed : AllFormedOnce sets)
theorem on_anew {p : Posts (last := last)} {k f} (on : Keys.On p k f) (model guards batch) : Keys.On (anew model guards p) k (newly (model, guards k) { f with batch }) := by
  have a : p.1.2.1 = f.weights := congrArg Prod.fst on.1
  unfold anew newly; rw [a]; dsimp only; split; swap; · exact on
  exact ⟨congrArg (model, ·.2) on.1, congrArg (fun z => (z.1, guards k, z.2.2)) on.2⟩
theorem on_first {p : Posts (last := last)} {k f} (on : Keys.On p k f) : ({ f with batch := [], client := [] } : ProofFiles) = firstOf p k := by simp only [firstOf, on.1, on.2]
theorem opensTagged {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) (bytes) {w s h c c'} (k : (staff.tagged.best.named (rooms.namesTagged bytes)).Opens staff.someTagged (w, s) (endRule.on h) c c') : (rooms.sealed bytes 0).Opens s w h (c, c') :=
  Rooms.Proof.opens_under staff bytes k
/-- What the provers wrote, on the first files or after a link. -/
abbrev Wrote (tags : Sides (last := last) → Bytes) (h : Hash) (y : ((keeper.bandAt tags).real (fittingAt keeper safeguards weights tags)).Kept) (m : (taggedFace sets).Mode) (requests : List ClientRequest) (files : ℕ → ProofFiles × Bytes) : Prop :=
  ((keeper.bandAt tags).C m.1).WroteBeside (weights.1 m.1, safeguards m.1) h (y.shown.1, (y.shown.2.2 m.1).1) (y.shown.2.1.2.1, (y.shown.2.2 m.1).2.1) m.2 requests files ∧ ((files 0).1.weights.head? = Option.some 1 ∨ Keys.On y.shown.2 m.1 (files 0).1)
abbrev Passes (h : Hash) (v : ServiceView (keyedAsRun sets)) : Prop := ∀ i k places file packages, v.batches[i]? = .some (⟨k, places⟩, file, packages) → let C := (keeper.staff k).troupe; ∃ bitCheck,
    (sets k).outer.Passes (C.relation (weights.1 k)) (C.right (weights.1 k, safeguards k)) (fun m => (C.room m.1).slots) h v.commitment (firstOf v.published k) (places, file, packages) bitCheck ∧ ∀ part, (i, (), part) ∈ v.parts → part = .some bitCheck
theorem started (made h c p) : ((stamping sets made).start c p).evaluate h = ((c, p, fun k => (indexingOf sets made k).run.evaluate h), (modelAnew sets made c p.1.2.1).evaluate h, fun k => (bothAnew sets made c k (firstOf p k)).evaluate h) := by
  simp only [stamping, evaluate_bind, evaluate_pure, DeterministicOracleAlgorithm.evaluate_each]
theorem taggedAt (made h c p m) : let m := (stamping sets made).mode (((stamping sets made).start c p).evaluate h) m; Sealing.Tagged (indexingOf sets made m.1) (sets m.1).named h m.2 := by rw [started]; rfl
theorem file_eq (made h k m f) : ∃ b, (((stamping sets made).file k m f).evaluate h).1.2.1 = newly (k.2.2 m.1) { f.1 with batch := b } := by
  simp only [stamping, Sealing.stamped, Sealing.recast, Sealing.pasted, evaluate_bind, evaluate_pure]; exact ⟨_, rfl⟩
theorem meekAt {tags s w a} (k : ((keeper.bandAt tags).real fun _ _ _ => True).Mild (weights, safeguards) s w a) : Keys.Meek (keeper.serviceAt safeguards weights tags) ((last + 1 + 2) * s) (6 * w + 2 * a + 6) := k.meek
theorem meekLinkedAt {tags s w a} (k : ((keeper.bandAt tags).real fun _ _ _ => True).Mild (weights, safeguards) s w a) : let K := (keeper.bandAt tags).real fun _ _ _ => True; let R := (keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).real
    ((∀ a, Keys.Tame s (R.model.relink K.trees K.leaves weights a)) ∧ ∀ k a, Keys.Tame s ((R.guard k).relink K.trees K.leaves (safeguards k) a)) → Keys.Meek (keeper.linkedAt budget safeguards weights tags) ((last + 1 + 2) * s) ((last + 1 + 2) * s + (6 * w + 2 * a + 6)) :=
  fun l => k.linked l budget
include formed
omit safeguards weights in
include keeper in
theorem both (h c kit first) : let made := (making sets).evaluate h; (bothAnew sets made c kit first).evaluate h = ((modelAnew sets made c first.weights).evaluate h, ((bothAnew sets made c kit first).evaluate h).2) :=
  Prod.ext (((madeOwn keeper formed h).2 kit).2 ..) rfl
set_option maxHeartbeats 800000 in
theorem opensAt {tags h y} (begun : ((keeper.bandAt tags).real (fittingAt keeper safeguards weights tags)).Begun (weights, safeguards) (endRule.on h) y) (model guards k) :
    Final.Provider.Opens (setup := (sets k).setup 0) (safeguards k) (weights.1 k) h (y.shown.1, ((anew model guards y.shown.2).2 k).1) := by
  obtain ⟨_, _, -, -, opens⟩ := (lendsAt keeper formed tags).1.held (steadyAt keeper formed tags · |>.1) (firmAt keeper formed tags le_rfl).1 (x := (weights, safeguards)) (admits := fittingAt keeper safeguards weights tags) begun k
  have k' := opensTagged (keeper.staff k) (bytesAt sets tags k) (opens (keeper.staff k).someTagged).2
  have e (files : PublicFiles) (bytes : Final.Seal) (t s w cs) : (files.sealed (bytes.stamped t)).Opens s w h cs ↔ (files.sealed bytes).Opens s w h cs := by obtain ⟨_, _, _ | _⟩ := files <;> rfl
  rw [show ((anew model guards y.shown.2).2 k).1 = (y.shown.2.2 k).1 by unfold anew; split <;> rfl]
  exact (e ((sets k).setup 0) ((sets k).setup 0).own _ _ _ _).1 k'
set_option maxHeartbeats 800000 in
theorem passesOf {h} {u : ServiceView (taggedFace sets)} : let made := (making sets).evaluate h; let tags := (indexes sets).tags made
    ((keeper.bandAt tags).real (fittingAt keeper safeguards weights tags)).Shows (weights, safeguards) h (Wrote keeper safeguards weights tags h) u → (∀ y ∈ u.batches, Sealing.Tagged (indexingOf sets made y.1.1) (sets y.1.1).named h y.1.2) →
    Passes keeper safeguards weights h ((stamping sets made).view h u) := by
  rintro made tags ⟨y, -, shown, each'⟩ tag i k places file packages e
  have posts : u.commitment = y.shown.1 ∧ u.published = y.shown.2 := Prod.mk.inj shown
  simp only [Recast.view, started] at e ⊢
  obtain ⟨⟨⟨k', m⟩, f, own⟩, at', e⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
  obtain rfl : k' = k := congrArg (·.1.1) e
  obtain ⟨requests, files, _, ⟨-, rfl⟩, ⟨wrote, on⟩, shared, part, mine⟩ := each' i _ at'
  have key := passes (each formed k') (keeper.staff k') _ ((madeOwn keeper formed h).2 k').1 (c := u.commitment) (first := firstOf u.published k') (f := f) (own := own) (tag _ (List.mem_of_getElem? at')) shared
    (by rw [show f.1 = _ from shared, posts.2]; exact on.imp_right fun z => ⟨_, rfl, on_first z⟩) (by rw [posts.1, posts.2]; exact wrote) mine
  cases e
  refine ⟨_, (congrArg (fun z => (sets k').outer.Passes _ _ _ h _ z _ _) ((firstOf_anew ..).trans (congrArg (newly · _) (both keeper formed h u.commitment k' (firstOf u.published k')).symm))).mpr key, fun z p => ?_⟩
  obtain ⟨⟨_, _, z⟩, q, ⟨⟩⟩ := List.mem_map.1 p
  rw [at', part z q]; rfl
theorem keepsAt (made k) (m : Places sets) (l) (y : fitting keeper safeguards weights m.1 m.2 l) : taggedFitting keeper safeguards weights ((stamping sets made).mode k m).1 ((stamping sets made).mode k m).2 l :=
  (Keyed.Proof.fits (each formed m.1) (keeper.staff m.1) ..).2 y
theorem keepsLinkedAt {turns q} (made k) : ∀ m l, (Limits.withLinks ⟨fun m : Places sets => fitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64, 2 ^ 64⟩).admits m l →
    (Limits.withLinks ⟨fun m : (taggedFace sets).Mode => taggedFitting keeper safeguards weights m.1 m.2, turns, q, 2 ^ 64⟩).admits (((stamping sets made).withLinks (Posts (last := last))).mode k m) l
  | none, _, y => y
  | .some m, _, y => keepsAt keeper safeguards weights formed made k m _ y
theorem showsAt (tags batches) : HoldsInEveryRun (keeper.serviceAt safeguards weights tags) ⟨fun m => taggedFitting keeper safeguards weights m.1 m.2, batches, 2 ^ 64, 2 ^ 64⟩ fun h u => SearchesFind h →
    ((keeper.bandAt tags).real (fittingAt keeper safeguards weights tags)).Shows (weights, safeguards) h (fun y m => (keeper.bandAt tags).Wrote (weights, safeguards) h y.shown m.1 m.2) u :=
  (lendsAt keeper formed tags).1.serves (steadyAt keeper formed tags · |>.1) (firmAt keeper formed tags le_rfl).1 (x := (weights, safeguards)) (admits := fittingAt keeper safeguards weights tags) (metAt keeper safeguards weights tags)
set_option maxHeartbeats 800000 in
theorem servedOf {hash} {asked : ServiceView (keyedInterface sets)} {u : ServiceView (taggedFace sets)} : let h := endRule.on hash; let made := (making sets).evaluate h; let tags := (indexes sets).tags made
    ((keeper.bandAt tags).real (fittingAt keeper safeguards weights tags)).Shows (weights, safeguards) h (fun y m => (keeper.bandAt tags).Wrote (weights, safeguards) h y.shown m.1 m.2) u → (∀ y ∈ u.batches, Sealing.Tagged (indexingOf sets made y.1.1) (sets y.1.1).named h y.1.2) →
    (asRun asked).onRequests (keeper.scores weights).tag = (stamping sets made).view h u → (∀ shown ∈ asked.batches, keeper.standsFor shown.2.1.1 = shown.1) → keeper.OnceServed safeguards weights hash asked := by
  rintro h made tags ⟨y, begun, shown, each'⟩ tag v back
  have all := passesOf keeper safeguards weights formed ⟨y, begun, shown, fun i s e => let ⟨r, f, p, a, b, c⟩ := each' i s e; ⟨r, f, p, a, ⟨b.2.beside _, .inr ⟨congrArg Prod.snd b.1.1, b.1.2⟩⟩, c⟩⟩ tag
  have posts : u.commitment = y.shown.1 ∧ u.published = y.shown.2 := Prod.mk.inj shown
  refine ⟨back, ?_⟩
  generalize asRun asked = view at *
  have c : view.commitment = y.shown.1 := (congrArg (·.commitment) v).trans posts.1
  have p : view.published = anew _ _ u.published := (congrArg (·.published) v).trans (congrArg ((stamping sets made).shows _) (started ..))
  refine ⟨fun k => by rw [c, p, posts.2]; exact opensAt keeper safeguards weights formed begun .., fun i k places file packages e => ⟨?_, ?_⟩⟩
  · have e' := congrArg (·.batches[i]?) v
    obtain ⟨⟨⟨k', m⟩, f, own⟩, at', e'⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans (e'.symm.trans (List.getElem?_map.trans (congrArg _ e))))
    obtain rfl : k' = k := congrArg (·.1.1) e'
    obtain ⟨_, files, _, -, ⟨on, -⟩, shared, -⟩ := each' i _ at'
    obtain ⟨b, t⟩ := file_eq made h _ ⟨k', m⟩ f
    rw [show file.2.1 = _ from (congrArg (·.2.1.2.1) e').symm.trans t, started, p]; dsimp only; rw [both keeper formed]
    exact on_first (on_anew (by rw [show f.1 = _ from shared, posts.2]; exact ⟨congrArg Prod.snd on.1, on.2⟩) ..)
  rw [← v] at all
  obtain ⟨bitCheck, a, parts⟩ := all i k places file _ (List.getElem?_map.trans (congrArg _ e))
  exact proves keeper safeguards weights parts a
set_option maxHeartbeats 800000 in
theorem showsLinkedAt (tags turns) : HoldsInEveryRun (keeper.linkedAt budget safeguards weights tags) (Limits.withLinks ⟨fun m : (taggedFace sets).Mode => taggedFitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64, 2 ^ 64⟩) fun h u =>
    (SearchesFind h → ((keeper.bandAt tags).real (fittingAt keeper safeguards weights tags)).ShowsLinked (weights, safeguards) h budget (Wrote keeper safeguards weights tags h) u) ∧
    ∀ turn m file own more, u.batches[turn]? = .some (.some m, .some (.inl file), own :: more) → (u.linkBefore turn).isSome → file.1.weights.head? = Option.some 1 := by
  have firm := firmAt keeper formed tags le_rfl; have lends := lendsAt keeper formed tags
  exact lends.1.marked (steadyAt keeper formed tags · |>.1) firm.1 firm.2 (x := (weights, safeguards)) (admits := fittingAt keeper safeguards weights tags) (metAt keeper safeguards weights tags) lends.2
set_option maxHeartbeats 800000 in
theorem servedLinkedOf {hash} {asked : ServiceView (keyedLinked sets)} {u : ServiceView (taggedTurns sets)} : let h := endRule.on hash; let made := (making sets).evaluate h; let tags := (indexes sets).tags made
    ((keeper.bandAt tags).real (fittingAt keeper safeguards weights tags)).ShowsLinked (weights, safeguards) h budget (Wrote keeper safeguards weights tags h) u →
    (∀ turn m file own more, u.batches[turn]? = .some (.some m, .some (.inl file), own :: more) → (u.linkBefore turn).isSome → file.1.weights.head? = Option.some 1) →
    (∀ y ∈ u.batches, ∀ m ∈ y.1, Sealing.Tagged (indexingOf sets made m.1) (sets m.1).named h m.2) →
    (asRun asked).onRequests (keeper.scoresLinked weights).tag = ((stamping sets made).withLinks _).view h u → (∀ shown ∈ asked.batches, shown.2.1.1.map keeper.standsFor = shown.1) → keeper.OnceServedLinked budget safeguards weights hash asked := by
  rintro h made tags ⟨y, begun, shown, within, lies, each'⟩ marks tag v back
  have all := passesOf keeper safeguards weights formed (u := u.withoutLinks) ⟨y, begun, shown, each'⟩ fun s m => by
    obtain ⟨⟨_ | n, _ | f | _, p⟩, z, e⟩ := List.mem_filterMap.1 m <;> cases e
    exact tag _ z _ rfl
  obtain ⟨s₁, s₂, s₃⟩ := Recast.view_withLinks (R := stamping sets made) (h := h) within
  have posts : u.commitment = y.shown.1 ∧ u.published = y.shown.2 := Prod.mk.inj shown
  refine ⟨back, ?_⟩
  generalize asRun asked = view at *
  obtain ⟨u₁, u₂, u₃⟩ := Final.Proof.untagged (keeper.scoresLinked weights).tag view
  have c : view.commitment = y.shown.1 := (congrArg (·.commitment) v).trans posts.1
  have p : view.published = anew _ _ u.published := (congrArg (·.published) v).trans (congrArg ((stamping sets made).shows _) (started ..))
  refine ⟨fun k => by rw [c, p, posts.2]; exact opensAt keeper safeguards weights formed begun .., fun t x e => ?_, fun t places file own more e => ?_, fun i k places file packages e => ?_⟩
  · erw [← v] at s₁; have := s₁ t _ (List.getElem?_map.trans (congrArg _ e)); erw [u₁] at this; simp only [List.forall_mem_map] at this; exact this
  · have e' := congrArg (·.batches[t]?) v
    simp only [ServiceView.onRequests, Recast.view, List.getElem?_map, show view.batches[t]? = _ from e, Option.map_some] at e'
    obtain ⟨⟨_ | n, _ | f | _, _ | ⟨_, _⟩⟩, m, e'⟩ := Option.map_eq_some_iff.1 e'.symm <;>
      simp only [Recast.shown, Recast.withLinks, evaluate_bind, evaluate_pure, Prod.mk.injEq, reduceCtorEq, false_and, and_false, Option.map_none, List.map_nil, List.map_cons, Option.some.injEq, Sum.inl.injEq, Option.bind_none, Option.bind_some, Sum.getRight?, Option.map_some] at e'
    obtain ⟨rfl, rfl, -⟩ := e'
    obtain ⟨b, z⟩ := file_eq made h (((stamping sets made).start u.commitment u.published).evaluate h) n f
    have l : view.linkBefore t = u.linkBefore t := congrFun (u₃.symm.trans ((congrArg (·.linkBefore) v).trans s₂)) t
    have on := lies t _ _ _ _ m; have mark := marks t _ _ _ _ m
    rw [z, l, p, started]; dsimp only; rw [both keeper formed]
    cases w : u.linkBefore t <;> erw [w] at on mark
    exacts [on_anew on .., by rw [Outer.newly_link (files := { f.1 with batch := b }) (mark rfl)]; exact on]
  erw [← s₃, ← v, u₂] at all
  obtain ⟨bitCheck, a, parts⟩ := all i k places file _ (List.getElem?_map.trans (congrArg _ e))
  exact proves keeper safeguards weights parts a
def goodLinkedAt (tags) (renews : keeper.Renews budget) : ((keeper.linksAt tags).keys (fittingAt keeper safeguards weights tags) fun k => ((keeper.bandAt tags).C k).shade).Good budget (weights, safeguards) ⟨keeper.opens, budget.batches, budget.links * keeper.reads, 1 / 2 ^ 180, 1 / 2 ^ 381⟩
    ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ (2 ^ 54) keeper.reads :=
  have firm := firmAt keeper formed tags (show 2 ^ 48 ≤ 2 ^ 52 by norm_num)
  have each k := (of_decide_eq_true (Rooms.Proof.steady (keeper.staff k)).2.1).2
  have most k : (keeper.staff k).links.opens ≤ keeper.reads := Finset.le_sup (f := fun kit => (keeper.staff kit).links.opens) (Finset.mem_univ k)
  have wide : 2 ^ 24 + 2 ≤ 2 ^ 26 := by norm_num
  { keys := goodAt keeper safeguards weights formed tags renews.1 fun k => (renews.2 k).1
    model := firm.1.1.renewal firm.2.1 wide ⟨(renews.2 0).1, (renews.2 0).1⟩ (renews.2 0).2 ((each 0 false).1.trans (most 0)) (each 0 false).2
    guard k := (firm.1.2 k).renewal (firm.2.2 k) wide ⟨(renews.2 k).1, (renews.2 k).1⟩ (renews.2 k).2 ((each k true).1.trans (most k)) (each k true).2
    room := ⟨le_rfl, le_rfl⟩ }
theorem tameAt (tags) (renews : keeper.Renews budget) : let K := (keeper.bandAt tags).real fun _ _ _ => True; let R := (keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).real
    (∀ a, Keys.Tame (2 ^ 52) (R.model.relink K.trees K.leaves weights a)) ∧ ∀ k a, Keys.Tame (2 ^ 52) ((R.guard k).relink K.trees K.leaves (safeguards k) a) :=
  let g := goodLinkedAt keeper budget safeguards weights formed tags renews; ⟨g.model.tame ((Band.other _).2 _) _, fun k => (g.guard k).tame ((Band.other _).2 _) _⟩
omit safeguards weights in
include keeper in
/-- Behind the first step, from all fixed tags. -/
theorem behindFirst (few : last < 16) {I : Interface} [Inhabited I.Package] {A B} {T : _ → Service I} {s b} (meek : ∀ x, Keys.Meek (T x) s b) {limits : Limits I.Mode} (most : s + (limits.queries + limits.batches * b) ≤ 2 ^ 90) {sim : _ → ServiceSimulator I A B} {leak ε}
    (zk : ∀ x, ZeroKnowledgeBy (sim x) (T x) leak { limits with queries := limits.queries + 2 ^ 48 } ε) :
    ZeroKnowledgeBy ((indexes sets).simulator id sim) (Service.after (making sets).asExperimentStep fun made => T ((indexes sets).tags made)) leak limits (ε + 1 / 2 ^ 143) :=
  Indexes.hides (goodIndexes formed) (by simp [indexes]; omega) (pack := id) (fun h => (madeOwn keeper formed h).1) (fun _ => rfl) (fun x => (meek x).both.1) (fun x => (meek x).both.2) most zk
omit keeper safeguards weights formed in
theorem fewAsked {s q t b : ℕ} (few : t ≤ 2 ^ 32) (u : s ≤ 2 ^ 60) (v : b ≤ 2 ^ 57) (w : q ≤ 2 ^ 88) : s + (q + t * b) ≤ 2 ^ 90 := by have := Nat.mul_le_mul few v; omega
omit keeper safeguards weights formed in
theorem more (e : ℝ≥0∞) : e + 1 / 2 ^ 143 + 1 / 2 ^ 250 ≤ e + 1 / 2 ^ 142 := by
  rw [add_assoc]; gcongr
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]; norm_num
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesAt {batches q} (serves : keeper.Serves batches) (le : q ≤ 2 ^ 67) (tags) : ZeroKnowledgeBy (keeper.simulatorAt tags) (keeper.serviceAt safeguards weights tags)
    (fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper safeguards weights)).told (weights, safeguards) y)) ⟨fun m => taggedFitting keeper safeguards weights m.1 m.2, batches, q, 2 ^ 64⟩ (1 / 2 ^ 131) :=
  (Star.remembered (I := taggedFace sets) ((lendsAt keeper formed tags).1.hides (steadyAt keeper formed tags · |>.1) (firmAt keeper formed tags le_rfl).1 (x := (weights, safeguards)) (admits := fittingAt keeper safeguards weights tags) (metAt keeper safeguards weights tags)
    (goodAt keeper safeguards weights formed tags (spare := 0) serves.1 serves.2.2) ⟨(0 : Fin (last + 1))⟩ q _)).mono' (le_self_add.trans (smallUpTo serves.1 serves.2.1 le))
omit formed in
theorem tellsAt (tags) : (fun y => PMF.pure (((keeper.bandAt tags).shade (fittingAt keeper safeguards weights tags)).tells (weights, safeguards) y)) =
    fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper safeguards weights)).tells (weights, safeguards) y) := funext fun | ⟨none, _⟩ | ⟨.some _, _⟩ => rfl
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesLinkedAt {turns q} (renews : keeper.Renews budget) (le : q ≤ 2 ^ 64 + turns * 2 ^ 51 + 2 ^ 58) (tags) : ZeroKnowledgeBy (keeper.simulatorLinkedAt budget tags) (keeper.linkedAt budget safeguards weights tags)
    (fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper safeguards weights)).tells (weights, safeguards) y)) (Limits.withLinks ⟨fun m : (taggedFace sets).Mode => taggedFitting keeper safeguards weights m.1 m.2, turns, q, 2 ^ 64⟩) (linkedError turns budget.links) := by
  have firm := firmAt keeper formed tags le_rfl
  have k := (lendsAt keeper formed tags).1.hidesLinked (steadyAt keeper formed tags · |>.1) firm.1 firm.2 (x := (weights, safeguards)) (admits := fittingAt keeper safeguards weights tags) (metAt keeper safeguards weights tags) (goodLinkedAt keeper budget safeguards weights formed tags renews) ⟨(0 : Fin (last + 1))⟩ turns q (2 ^ 64)
  erw [tellsAt keeper safeguards weights tags] at k
  exact (Star.remembered (I := taggedTurns sets) k).mono' (le_self_add.trans (smallLinked renews.1 rfl le))
end Proof

/-! ## The statements -/

open Sets.Proof
variable (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets) (formed : AllFormedOnce sets)
include formed
/-- **Statement 4 under keys.** -/
theorem Keeper.onceCompleteness (batches) : HoldsInEveryRun (keeper.onceService safeguards weights) (keeper.limits batches) (keeper.OnceServed safeguards weights) := by
  have added := Recast.holdsBehind (R := stamping sets) (same := fun _ => rfl) (kept := fun _ => id) (first := (making sets).asExperimentStep) (admits := fun m => fitting keeper safeguards weights m.1 m.2) (keepsAt keeper safeguards weights formed) (fun _ => rfl)
    (G := fun made h m => Sealing.Tagged (indexingOf sets made m.1) (sets m.1).named h m.2) taggedAt fun made => showsAt keeper safeguards weights formed ((indexes sets).tags made) batches
  have all := Routing.holds (I := keyedAsRun sets) (keeps keeper safeguards weights) (HoldsInEveryRun.onRequests (I := keyedAsRun sets) (change := (keeper.scores weights).tag) added fun _ _ => id)
  suffices k : HoldsInEveryRun (I := keyedInterface sets) _ (keeper.limits batches) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → keeper.OnceServed safeguards weights hash view from
    fun run h view seen => Compiler.Proof.underRule_of_found k (fun _ _ _ => id) run h view seen h rfl
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨made, m, u, ⟨shows, tags⟩, v⟩, back⟩ := all run _ view seen
  rw [Ride.run_step, PMF.mem_support_pure_iff] at m; subst m
  exact servedOf keeper safeguards weights formed (shows finds) tags v back
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
/-- **Statement 5 under keys.** The leak is that without keys. -/
theorem Keeper.onceZeroKnowledge {batches} (serves : keeper.Serves batches) :
    ZeroKnowledgeBy keeper.onceSimulator (keeper.onceService safeguards weights) (keeper.leak safeguards weights) (keeper.limits batches) (1 / 2 ^ 131 + 1 / 2 ^ 142) := by
  have := serves.1; have := serves.2.1
  have near := behindFirst keeper formed serves.1 (T := keeper.serviceAt safeguards weights) (sim := keeper.simulatorAt) (fun x => meekAt keeper safeguards weights (mildAt keeper safeguards weights formed x serves.1))
    (limits := ⟨fun m => taggedFitting keeper safeguards weights m.1 m.2, batches, 2 ^ 64 + batches * (5 * 2 ^ 47 + 4) + ((last + 1) * 2 ^ 53 + (2 ^ 49 + (last + 1) * 2 ^ 49)), 2 ^ 64⟩) (by show (last + 1 + 2) * _ + (_ + batches * _ + _ + batches * _) ≤ _; omega)
    (leak := fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper safeguards weights)).told (weights, safeguards) y)) (ε := 1 / 2 ^ 131)
    (hidesAt keeper safeguards weights formed serves (by show _ + batches * _ + _ + _ ≤ _; omega))
  have added := Recast.hidesBehind (R := stamping sets) (same := fun _ => rfl) (kept := fun _ => id) (part := fun f x => (f.2.1, x.2)) (limits := ⟨fun m => taggedFitting keeper safeguards weights m.1 m.2, batches, 2 ^ 64, 2 ^ 64⟩) (admits := fun m => fitting keeper safeguards weights m.1 m.2)
    (keepsAt keeper safeguards weights formed) (told := fun b => PMF.pure ((keeper.band.shade (fitting keeper safeguards weights)).told (weights, safeguards) b)) (fun _ _ _ => rfl) (stamps formed) near
  have k := (Routing.hides (I := keyedAsRun sets) (keeps keeper safeguards weights) (Grading.zeroKnowledge (I := keyedAsRun sets) (keeper.scores weights) (limits := ⟨fun m => fitting keeper safeguards weights m.1 m.2, batches, 2 ^ 64, 2 ^ 64⟩)
    ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)).underRule endRule_rare
  rw [← leak_eq]
  exact k.mono' (more _)
/-- **Statement 4 under keys, with links.** -/
theorem Keeper.onceCompletenessWithLinks (turns) : HoldsInEveryRun (keeper.onceServiceLinked budget safeguards weights) (keeper.limitsLinked turns) (keeper.OnceServedLinked budget safeguards weights) := by
  have added := Recast.holdsBehind (R := fun made => (stamping sets made).withLinks _) (back := Option.map fun m => ⟨m.1, ((sets m.1).named m.2).1⟩) (same := fun _ => rfl) (kept := fun _ => id) (first := (making sets).asExperimentStep) (keepsLinkedAt keeper safeguards weights formed (turns := turns))
    (part := fun | .some (.inl f) => fun x => (f.2.1, x.2) | _ => id) (fun _ => funext fun | none | .some (.inl _) | .some (.inr _) => rfl) (G := fun made h y => ∀ m ∈ y, Sealing.Tagged (indexingOf sets made m.1) (sets m.1).named h m.2)
    (fun | _, _, _, _, none => nofun | made, h, c, p, .some m => by rintro _ ⟨⟩; exact taggedAt made h c p m) fun made => showsLinkedAt keeper budget safeguards weights formed ((indexes sets).tags made) turns
  have all := Routing.holds (I := keyedTurnsAsRun sets) (keepsLinked keeper safeguards weights) (HoldsInEveryRun.onRequests (I := keyedTurnsAsRun sets) (change := (keeper.scoresLinked weights).tag) added fun _ _ => id)
  suffices k : HoldsInEveryRun (I := keyedLinked sets) _ (keeper.limitsLinked turns) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → keeper.OnceServedLinked budget safeguards weights hash view from
    fun run h view seen => Compiler.Proof.underRule_of_found k (fun _ _ _ => id) run h view seen h rfl
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨made, m, u, ⟨⟨shows, marks⟩, tags⟩, v⟩, back⟩ := all run _ view seen
  rw [Ride.run_step, PMF.mem_support_pure_iff] at m; subst m
  exact servedLinkedOf keeper budget safeguards weights formed (shows finds) marks tags v back
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
/-- **Statement 5 under keys, with links**, up to 2^32 turns. The leak is that without keys. -/
theorem Keeper.onceZeroKnowledgeWithLinks (renews : keeper.Renews budget) {turns} (few : turns ≤ 2 ^ 32) :
    ZeroKnowledgeBy (keeper.onceSimulatorLinked budget) (keeper.onceServiceLinked budget safeguards weights) (keeper.leakLinked safeguards weights) (keeper.limitsLinked turns) (linkedError turns budget.links + 1 / 2 ^ 142) := by
  have := renews.1
  have near := behindFirst keeper formed renews.1 (T := keeper.linkedAt budget safeguards weights) (sim := keeper.simulatorLinkedAt budget) (fun x => meekLinkedAt keeper budget safeguards weights (mildAt keeper safeguards weights formed x renews.1) (tameAt keeper budget safeguards weights formed x renews))
    (limits := Limits.withLinks ⟨fun m : (taggedFace sets).Mode => taggedFitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64 + turns * (5 * 2 ^ 47 + 4) + ((last + 1) * 2 ^ 53 + (2 ^ 49 + (last + 1) * 2 ^ 49)), 2 ^ 64⟩)
    (fewAsked few (by omega) (by omega) (by show _ + turns * _ + _ ≤ _; omega))
    (leak := fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper safeguards weights)).tells (weights, safeguards) y)) (ε := linkedError turns budget.links)
    (hidesLinkedAt keeper budget safeguards weights formed renews (turns := turns) (q := 2 ^ 64 + turns * (5 * 2 ^ 47 + 4) + ((last + 1) * 2 ^ 53 + (2 ^ 49 + (last + 1) * 2 ^ 49)) + 2 ^ 48) (by omega))
  have added := Recast.hidesBehind (R := fun made => (stamping sets made).withLinks _) (back := Option.map fun m => ⟨m.1, ((sets m.1).named m.2).1⟩) (same := fun _ => rfl) (kept := fun _ => id) (part := fun | .some (.inl f) => fun x => (f.2.1, x.2) | _ => id)
    (limits := Limits.withLinks ⟨fun m : (taggedFace sets).Mode => taggedFitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64, 2 ^ 64⟩) (keepsLinkedAt keeper safeguards weights formed (turns := turns))
    (told := fun b => PMF.pure ((keeper.band.shade (fitting keeper safeguards weights)).tells (weights, safeguards) b)) (fun | _, _, ⟨none, _⟩ => rfl | _, _, ⟨.some _, _⟩ => rfl) (fun made => (stamps formed made).withLinks _) near
  have k := (Routing.hides (I := keyedTurnsAsRun sets) (keepsLinked keeper safeguards weights) (Grading.zeroKnowledge (I := keyedTurnsAsRun sets) (keeper.scoresLinked weights)
    (limits := Limits.withLinks ⟨fun m => fitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64, 2 ^ 64⟩) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)).underRule endRule_rare
  rw [← leakLinked_eq]
  exact k.mono' (more _)
end KL.Final.Sets
