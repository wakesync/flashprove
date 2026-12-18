-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysOnceLateLinked.lean: 4 and 5 of KL/FinalKeysLateLinked under keys for batches and one-time files. After KL/FinalKeysKeyedLateLinked. -/
import KL.FinalKeysOnceLate
import KL.FinalKeysKeyedLateLinked
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets)
namespace Keeper
/-- As stamping, but a batch shows the first files of its safeguard, with their openings. -/
def stampingJoined (made : Made (last := last)) : Recast keeper.joining.joinFace (Places sets) Star.Posted (Star.Posted × (keyedAsRun sets).BatchFile) where
  Known := (Commitment × Star.Posted × ∀ kit, (indexingOf sets made kit).Made) × Bytes
  start c p := do pure ((c, p, ← DeterministicOracleAlgorithm.each fun kit => (indexingOf sets made kit).run), ← modelAnew sets made c p.2.1)
  shows p k := modelPost k.2 p
  mode k m := ⟨m.1, (adder sets made m.1).mode ((k.1.1, CodeToy.Argument.noFiles, k.1.2.2 m.1), [], []) m.2⟩
  back m := ⟨m.1, ((sets m.1).named m.2).1⟩
  back_mode _ _ := rfl
  file k m f := do
    let first := firstOf (k.1.2.1, fun _ => f.1) m.1; let new ← bothAnew sets made k.1.1 m.1 first
    let z ← (adder sets made m.1).file ((k.1.1, first, k.1.2.2 m.1), new) m.2 f.2
    pure (((anew k.2 (fun _ => new.2) (k.1.2.1, fun _ => f.1)).2 m.1, z.1), z.2)
  part f x := (f.2.2.1, x.2)
abbrev stampedJoined := Recast.behind (fun made => (keeper.stampingJoined made).withLinks keeper.joining.Some) (Option.map fun m => ⟨m.1, ((sets m.1).named m.2).1⟩) (fun | some (.inl f) => fun x => (f.2.2.1, x.2) | _ => id) (fun _ => rfl) fun _ => id
def lateLinkedAt (tags : Sides (last := last) → Bytes) : Service keeper.joining.lateLinked := ((keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).real).lateService budget (weights, safeguards)
/-- **The service under keys, with links**, which commits a safeguard when a batch first names its kit. -/
def onceLateLinked : Service (naming keeper.keyedJoined) := Service.underRule endRule <| routed (I := keeper.keyedJoined) (keeper.routeLinked safeguards weights) (Service.grading (I := keeper.keyedJoined)
  (Service.recast keeper.stampedJoined (.after (making sets).asExperimentStep fun made => keeper.lateLinkedAt budget safeguards weights ((indexes sets).tags made)) :) (keeper.scoresLinked weights))
/-- The view is a part of one with all posts, at the same modes, in which all are served under keys. -/
def OnceServedLateLinked (hash : Hash) (asked : ServiceView (naming keeper.keyedJoined)) : Prop := ∃ whole : ServiceView (keyedLinked sets), keeper.PartOf (asRun asked) (asRun whole) ∧
  whole.batches.map (·.1) = asked.batches.map (·.1) ∧ keeper.OnceServedLinked budget safeguards weights hash whole
def simulatorLateLinkedAt (tags : Sides (last := last) → Bytes) : ServiceSimulator keeper.joining.lateLinked (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  ServiceSimulator.extend (I := keeper.joining.lateLinked) (((keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).shade).lateSimulator budget) (Star.same _).remembering
def onceLateLinkedSimulator : ServiceSimulator (naming keeper.keyedJoined) (Option (Places sets) × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) := routedSimulator (I := keeper.keyedJoined) (ServiceSimulator.grading (I := keeper.keyedJoined)
  (keeper.stampedJoined.simulator ((indexes sets).simulator id (keeper.simulatorLateLinkedAt budget)) :) carrierLinked)
end Keeper
variable (formed : AllFormedOnce sets)
namespace Proof
theorem startedJoined (made h c p) : ((keeper.stampingJoined made).start c p).evaluate h = ((c, p, fun k => (indexingOf sets made k).run.evaluate h), (modelAnew sets made c p.2.1).evaluate h) := by
  simp only [Keeper.stampingJoined, evaluate_bind, evaluate_pure, DeterministicOracleAlgorithm.evaluate_each]
set_option maxHeartbeats 1600000 in
theorem alongAt {made h c p posts ix model} {a : VerifiableInference.Shown keeper.joining.lateLinked} {w : VerifiableInference.Shown keeper.joining.linked} (k : Keys.Beside posts a w) : let both k := (bothAnew sets made c k (firstOf (p, posts) k)).evaluate h
    let a' := ((keeper.stampingJoined made).withLinks _).shown h ((c, p, ix), model) a; let w' := ((stamping sets made).withLinks _).shown h ((c, (p, posts), ix), model, both) w
    keeper.Along (anew model (both · |>.2) (p, posts)).2 a' w' ∧ ((keeper.stampingJoined made).withLinks keeper.joining.Some).part a'.2.1 = ((stamping sets made).withLinks (Posts (last := last))).part w'.2.1 := by
  obtain ⟨m, f, own⟩ := a; obtain ⟨_, g, _⟩ := w; obtain ⟨⟨⟩, ⟨⟩, x, y, z⟩ := k
  obtain _ | ⟨post, f⟩ | l := f
  · rcases z rfl with e | e <;> dsimp only at e <;> subst e
    · cases m <;> exact ⟨⟨rfl, rfl, nofun, nofun, fun _ => .inl rfl⟩, rfl⟩
    · rcases g with _ | _ | _ <;> exact ⟨⟨rfl, rfl, nofun, nofun, fun _ => .inr rfl⟩, rfl⟩
  · obtain ⟨⟨⟩, e⟩ := x _ rfl
    obtain _ | m := m; · exact ⟨⟨rfl, rfl, nofun, nofun, fun _ => .inl rfl⟩, rfl⟩
    obtain rfl : post = posts m.1 := e _ rfl
    simp only [Recast.shown, Recast.withLinks, Keeper.stampingJoined, stamping, evaluate_bind, evaluate_pure]
    exact ⟨⟨rfl, rfl, by rintro _ ⟨⟩; exact ⟨rfl, by rintro _ ⟨⟩; unfold anew; split <;> rfl⟩, nofun, nofun⟩, rfl⟩
  · obtain ⟨l', ⟨⟩, e⟩ := y _ rfl
    cases m <;> exact ⟨⟨rfl, rfl, nofun, by rintro _ ⟨⟩; exact ⟨_, rfl, e⟩, nofun⟩, rfl⟩
set_option maxHeartbeats 1600000 in
theorem partOfAt {made h} {v : ServiceView keeper.joining.lateLinked} {u : ServiceView keeper.joining.linked} (k : Keys.Partly v u) : keeper.PartOf (((keeper.stampingJoined made).withLinks _).view h v) (((stamping sets made).withLinks _).view h u) := by
  obtain ⟨c, p, l, x, _, _⟩ := v; obtain ⟨_, ⟨_, posts⟩, m, _, _, _⟩ := u; obtain ⟨⟨⟩, k⟩ := k
  have a : (((keeper.stampingJoined made).withLinks keeper.joining.Some).start c p).evaluate h = _ := startedJoined keeper made h c p
  have b : (((stamping sets made).withLinks (Posts (last := last))).start c (p, posts)).evaluate h = _ := started made h c (p, posts)
  unfold Recast.view; dsimp only; erw [a, b]
  refine ⟨congrArg₂ (fun y z => (c, y, z)) (by exact (anew_fst _ _ (p, posts)).symm) (List.map_congr_left fun e _ => congrArg (fun z => (e.1, e.2.1, z)) ?_), List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (k.imp fun _ _ y => (alongAt keeper y).1))⟩
  dsimp only at k; generalize e.1 = i; clear a b
  induction k generalizing i with
  | nil => rfl
  | cons y _ ih => cases i; exacts [congrArg (e.2.2.map ·) (alongAt keeper y).2, ih _]
include formed
theorem stampsJoined (made) : (keeper.stampingJoined made).Asks ((last + 1) * 2 ^ 53 + 2 ^ 49) (2 ^ 49 + (5 * 2 ^ 47 + 4)) := by
  have all {a b c d} (k : (∀ kit, (indexingOf sets made kit).run.asExperimentStep.QueryBound a) ∧ (∀ c w, (modelAnew sets made c w).asExperimentStep.QueryBound b) ∧ (∀ x kit first, (bothAnew sets made x kit first).asExperimentStep.QueryBound c) ∧
      ∀ kit k m f, ((adder sets made kit).file k m f).asExperimentStep.QueryBound d) : (keeper.stampingJoined made).Asks ((last + 1) * a + b) (c + d) :=
    ⟨fun _ _ => Ride.qb_bind (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (k.2.1 ..)) _ _ (DeterministicOracleAlgorithm.each_asks k.1),
      fun _ _ _ => Ride.qb_bind (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (k.2.2.2 ..)) _ _ (k.2.2.1 ..)⟩
  exact all (cheap formed made)
theorem keepsJoinedAt {turns q} (made k) : ∀ m l, (Limits.withLinks ⟨fun m : Places sets => fitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64, 2 ^ 64⟩).admits m l →
    (Limits.withLinks ⟨fun m : (taggedFace sets).Mode => taggedFitting keeper safeguards weights m.1 m.2, turns, q, 2 ^ 64⟩).admits (((keeper.stampingJoined made).withLinks keeper.joining.Some).mode k m) l
  | none, _, y => y
  | .some m, _, y => (Keyed.Proof.fits (each formed m.1) (keeper.staff m.1) ..).2 y
omit formed in
theorem meekLateLinked {tags s w a} (mild : ((keeper.bandAt tags).real fun _ _ _ => True).Mild (weights, safeguards) s w a) (tame : let K := (keeper.bandAt tags).real fun _ _ _ => True; let R := (keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).real
    (∀ a, Keys.Tame s (R.model.relink K.trees K.leaves weights a)) ∧ ∀ k a, Keys.Tame s ((R.guard k).relink K.trees K.leaves (safeguards k) a)) :
    Keys.Meek (keeper.lateLinkedAt budget safeguards weights tags) (2 * s) ((last + 1 + 2) * s + (6 * w + 2 * a + 6)) := mild.lateLinked tame budget
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesLateLinkedAt {turns q} (renews : keeper.Renews budget) (le : q ≤ 2 ^ 64 + turns * 2 ^ 51 + 2 ^ 58) (tags) : ZeroKnowledgeBy (keeper.simulatorLateLinkedAt budget tags) (keeper.lateLinkedAt budget safeguards weights tags)
    (fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper safeguards weights)).tells (weights, safeguards) y)) (Limits.withLinks ⟨fun m : (taggedFace sets).Mode => taggedFitting keeper safeguards weights m.1 m.2, turns, q, 2 ^ 64⟩) (linkedError turns budget.links) := by
  have firm := firmAt keeper formed tags le_rfl
  have k := Band.lateLinked ((lendsAt keeper formed tags).1.hidesLinked (steadyAt keeper formed tags · |>.1) firm.1 firm.2 (x := (weights, safeguards)) (admits := fittingAt keeper safeguards weights tags) (metAt keeper safeguards weights tags) (goodLinkedAt keeper budget safeguards weights formed tags renews) ⟨(0 : Fin (last + 1))⟩ turns q (2 ^ 64))
  erw [tellsAt keeper safeguards weights tags] at k
  exact (Star.remembered (I := keeper.joining.lateLinked) k).mono' (le_self_add.trans (smallLinked renews.1 rfl le))
end Proof
open Sets.Proof
include formed
set_option maxHeartbeats 800000 in
/-- **4 under keys, with links**, for safeguards that come later. -/
theorem Keeper.onceCompletenessLateWithLinks (turns) : HoldsInEveryRun (keeper.onceLateLinked budget safeguards weights) (keeper.limitsLinked turns) (keeper.OnceServedLateLinked budget safeguards weights) := by
  have added := Recast.holdsBehind (R := fun made => (keeper.stampingJoined made).withLinks keeper.joining.Some) (back := Option.map fun m => ⟨m.1, ((sets m.1).named m.2).1⟩) (same := fun _ => rfl) (kept := fun _ => id) (first := (making sets).asExperimentStep) (keepsJoinedAt keeper safeguards weights formed (turns := turns))
    (part := fun | .some (.inl f) => fun x => (f.2.2.1, x.2) | _ => id) (fun _ => funext fun | none | .some (.inl _) | .some (.inr _) => rfl) (G := fun made h y => ∀ m ∈ y, Sealing.Tagged (indexingOf sets made m.1) (sets m.1).named h m.2)
    (fun | _, _, _, _, none => nofun | made, h, c, p, .some m => by rintro _ ⟨⟩; erw [startedJoined]; rfl)
    fun made => Keys.holds_lateLinked ((keeper.linksAt ((indexes sets).tags made)).keys (fun _ _ _ => True) fun k => ((keeper.bandAt ((indexes sets).tags made)).C k).real) budget (weights, safeguards) (showsLinkedAt keeper budget safeguards weights formed ((indexes sets).tags made) turns)
  have all := Routing.holds (I := keeper.keyedJoined) (keepsLinked keeper safeguards weights) (HoldsInEveryRun.onRequests (I := keeper.keyedJoined) (change := (keeper.scoresLinked weights).tag) added fun _ _ => id)
  suffices k : HoldsInEveryRun (I := naming keeper.keyedJoined) _ (keeper.limitsLinked turns) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → keeper.OnceServedLateLinked budget safeguards weights hash view from
    fun run h view seen => Compiler.Proof.underRule_of_found k (fun _ _ _ => id) run h view seen h rfl
  rintro run _ asked seen finds hash rfl
  obtain ⟨⟨made, m, v, ⟨⟨u, part, shows, marks⟩, tags⟩, e⟩, back⟩ := all run _ asked seen
  rw [Ride.run_step, PMF.mem_support_pure_iff] at m; subst m
  have p := partOfAt keeper (made := (making sets).evaluate (endRule.on hash)) (h := endRule.on hash) part
  have e₀ : ServiceView.onRequests (I := keeper.keyedJoined) (keeper.scoresLinked weights).tag (asRun asked) = ((keeper.stampingJoined ((making sets).evaluate (endRule.on hash))).withLinks keeper.joining.Some).view (endRule.on hash) v := e
  rw [← e₀] at p
  obtain ⟨w, e', part', modes⟩ := wholeOf keeper asked p
  refine ⟨w, part', by have := congrArg (List.map Prod.fst) modes; rw [List.map_map, List.map_map] at this; exact this, servedLinkedOf keeper budget safeguards weights formed (shows finds) marks (fun y m => ?_) e' fun s m => ?_⟩
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m
    have := (List.forall₂_iff_get.1 part.2).2 i (part.2.length_eq ▸ lt) lt
    exact this.1 ▸ tags _ (List.get_mem ..)
  obtain ⟨t, m, e⟩ := List.mem_map.1 ((congrArg ((s.1, s.2.1.1) ∈ ·) modes).mp (List.mem_map.2 ⟨s, m, rfl⟩))
  exact (congrArg (fun q => q.2.map keeper.standsFor = q.1) e).mp (back t m)
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
/-- **5 under keys, with links**, for safeguards that come later, up to 2^32 turns. -/
theorem Keeper.onceZeroKnowledgeLateWithLinks (renews : keeper.Renews budget) {turns} (few : turns ≤ 2 ^ 32) :
    ZeroKnowledgeBy (keeper.onceLateLinkedSimulator budget) (keeper.onceLateLinked budget safeguards weights) (keeper.leakLinked safeguards weights) (keeper.limitsLinked turns) (linkedError turns budget.links + 1 / 2 ^ 142) := by
  have := renews.1
  have near := behindFirst keeper formed renews.1 (T := keeper.lateLinkedAt budget safeguards weights) (sim := keeper.simulatorLateLinkedAt budget) (fun x => meekLateLinked keeper budget safeguards weights (mildAt keeper safeguards weights formed x renews.1) (tameAt keeper budget safeguards weights formed x renews))
    (limits := Limits.withLinks ⟨fun m : (taggedFace sets).Mode => taggedFitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64 + turns * (2 ^ 49 + (5 * 2 ^ 47 + 4)) + ((last + 1) * 2 ^ 53 + 2 ^ 49), 2 ^ 64⟩)
    (fewAsked few (by omega) (by omega) (by show _ + turns * _ + _ ≤ _; omega))
    (leak := fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper safeguards weights)).tells (weights, safeguards) y)) (ε := linkedError turns budget.links)
    (hidesLateLinkedAt keeper budget safeguards weights formed renews (turns := turns) (q := 2 ^ 64 + turns * (2 ^ 49 + (5 * 2 ^ 47 + 4)) + ((last + 1) * 2 ^ 53 + 2 ^ 49) + 2 ^ 48) (by omega))
  have added := Recast.hidesBehind (R := fun made => (keeper.stampingJoined made).withLinks keeper.joining.Some) (back := Option.map fun m => ⟨m.1, ((sets m.1).named m.2).1⟩) (same := fun _ => rfl) (kept := fun _ => id) (part := fun | .some (.inl f) => fun x => (f.2.2.1, x.2) | _ => id)
    (limits := Limits.withLinks ⟨fun m : (taggedFace sets).Mode => taggedFitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64, 2 ^ 64⟩) (keepsJoinedAt keeper safeguards weights formed (turns := turns))
    (told := fun b => PMF.pure ((keeper.band.shade (fitting keeper safeguards weights)).tells (weights, safeguards) b)) (fun | _, _, ⟨none, _⟩ => rfl | _, _, ⟨.some _, _⟩ => rfl) (fun made => (stampsJoined keeper formed made).withLinks _) near
  have k := (Routing.hides (I := keeper.keyedJoined) (keepsLinked keeper safeguards weights) (Grading.zeroKnowledge (I := keeper.keyedJoined) (keeper.scoresLinked weights)
    (limits := Limits.withLinks ⟨fun m => fitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64, 2 ^ 64⟩) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)).underRule endRule_rare
  rw [← leakLinked_eq]
  exact k.mono' (more _)
end KL.Final.Sets
