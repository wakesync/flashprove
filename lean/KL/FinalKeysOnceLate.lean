-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysOnceLate.lean: 4 and 5 of KL/FinalKeysLate under keys for batches and one-time files. After KL/FinalKeysKeyedLate. -/
import KL.FinalKeysOnce
import KL.FinalKeysKeyedLate
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- The post of the weights with this one-time file. -/
def modelPost (model : Bytes) (p : Star.Posted) : Star.Posted := if p.2.1.head? = some 0 ∧ model.head? = some 0 then (p.1, model, p.2.2) else p
/-- As stamping, but a batch's one-time files get their openings with the batch. -/
def stampingLate (made : Made (last := last)) : Recast (taggedLate sets) (Places sets) Star.Posted ((Tag × Bytes) × (taggedLate sets).BatchFile) where
  Known := (Commitment × ∀ kit, (indexingOf sets made kit).Made) × Bytes
  start c p := do pure ((c, ← DeterministicOracleAlgorithm.each fun kit => (indexingOf sets made kit).run), ← modelAnew sets made c p.2.1)
  shows p k := modelPost k.2 p
  mode k m := ⟨m.1, (adder sets made m.1).mode ((k.1.1, CodeToy.Argument.noFiles, k.1.2 m.1), [], []) m.2⟩
  back m := ⟨m.1, ((sets m.1).named m.2).1⟩
  back_mode _ _ := rfl
  file k m f := do let first := { f.1 with batch := [], client := [] }; (adder sets made m.1).file ((k.1.1, first, k.1.2 m.1), ← bothAnew sets made k.1.1 m.1 first) m.2 f
  part f x := (f.2.1, x.2)
abbrev stampedLate := Recast.behind (stampingLate sets) (fun m => ⟨m.1, ((sets m.1).named m.2).1⟩) (fun f x => (f.2.1, x.2)) (fun _ => rfl) fun _ => id
variable {sets} (keeper : Keeper sets) (safeguards : Safeguards sets) (weights : Weights sets)
namespace Keeper
def lateAt (tags : Sides (last := last) → Bytes) : Service (taggedLate sets) := ((keeper.bandAt tags).real fun _ _ _ => True).lateService (weights, safeguards)
/-- **The service under keys**, which commits a safeguard when a batch first names its kit. All indexes are made at the start. -/
def onceLateService : Service (keyedLateInterface sets) := Service.underRule endRule <| routed (I := keyedLateAsRun sets) (keeper.route safeguards weights) (Service.grading (I := keyedLateAsRun sets)
  (Service.recast (stampedLate sets) (.after (making sets).asExperimentStep fun made => keeper.lateAt safeguards weights ((indexes sets).tags made)) :) (keeper.scores weights))
def OnceServedLate (hash : Hash) (asked : ServiceView (keyedLateInterface sets)) : Prop := ∃ posts, keeper.OnceServed safeguards weights hash { asked with published := (asked.published, posts) }
def simulatorLateAt (tags : Sides (last := last) → Bytes) : ServiceSimulator (taggedLate sets) (List Bool × List ℕ) (List ℕ) := ServiceSimulator.extend (I := taggedLate sets) ((keeper.bandAt tags).shade fun _ _ _ => True).lateSimulator (Star.same _).remembering
def onceLateSimulator : ServiceSimulator (keyedLateInterface sets) (Places sets × List (Option ℕ) × List Bool × List ℕ) (List ℕ) :=
  routedSimulator (I := keyedLateAsRun sets) (ServiceSimulator.grading (I := keyedLateAsRun sets) ((stampedLate sets).simulator ((indexes sets).simulator id keeper.simulatorLateAt)) carrier)
end Keeper
variable (formed : AllFormedOnce sets)
namespace Proof
theorem anew_fst (model guards) (p : Posts (last := last)) : (anew model guards p).1 = modelPost model p.1 := by unfold anew modelPost; split <;> rfl
theorem startedLate (made h c p) : ((stampingLate sets made).start c p).evaluate h = ((c, fun k => (indexingOf sets made k).run.evaluate h), (modelAnew sets made c p.2.1).evaluate h) := by
  simp only [stampingLate, evaluate_bind, evaluate_pure, DeterministicOracleAlgorithm.evaluate_each]
theorem shownLate {made h c p ix model} {y : VerifiableInference.Shown (taggedLate sets)} (on : { y.2.1.1 with batch := [], client := [] } = firstOf p y.1.1) :
    (stamping sets made).shown h ((c, p, ix), model, fun k => (bothAnew sets made c k (firstOf p k)).evaluate h) y = (stampingLate sets made).shown h ((c, ix), model) y := by
  have e : ((stamping sets made).file ((c, p, ix), model, fun k => (bothAnew sets made c k (firstOf p k)).evaluate h) y.1 y.2.1).evaluate h = ((stampingLate sets made).file ((c, ix), model) y.1 y.2.1).evaluate h := by
    refine .trans ?_ (evaluate_bind ..).symm; rw [on]; rfl
  exact congrArg (fun z => (((stamping sets made).back y.1, z.1, y.2.2.map fun own => (own.1, z.2 own.2)) : VerifiableInference.Shown (keyedAsRun sets))) e
set_option maxHeartbeats 1600000 in
theorem lateViewAt (made h) (u : ServiceView (taggedLate sets)) (posts) (on : ∀ y ∈ u.batches, { y.2.1.1 with batch := [], client := [] } = firstOf (u.published, posts) y.1.1) :
    ∃ posts', (stamping sets made).view h { u with published := (u.published, posts) } = let v := (stampingLate sets made).view h u; { v with published := (v.published, posts') } := by
  have e : ∀ y ∈ u.batches, (stamping sets made).shown h (((stamping sets made).start u.commitment (u.published, posts)).evaluate h) y = (stampingLate sets made).shown h (((stampingLate sets made).start u.commitment u.published).evaluate h) y := fun y m => by
    rw [started, startedLate]; exact shownLate (on y m)
  have a : ((stamping sets made).view h { u with published := (u.published, posts) }).batches = ((stampingLate sets made).view h u).batches := List.map_congr_left e
  have b : ((stamping sets made).view h { u with published := (u.published, posts) }).parts = ((stampingLate sets made).view h u).parts := List.map_congr_left fun x _ => congrArg (fun z => (x.1, x.2.1, z))
    (Option.bind_congr fun y m => congrArg (fun s : VerifiableInference.Shown (keyedAsRun sets) => x.2.2.map ((stamping sets made).part s.2.1)) (e y (List.mem_of_getElem? m)))
  let P := ((stamping sets made).view h { u with published := (u.published, posts) }).published
  have c : P = (((stampingLate sets made).view h u).published, P.2) := Prod.ext (by
    show ((stamping sets made).shows _ _).1 = (stampingLate sets made).shows _ _
    rw [started, startedLate]; exact anew_fst ..) rfl
  exact ⟨P.2, (congrFun (congrArg₂ (fun a b p => ({ commitment := u.commitment, published := p, batches := a, parts := b, queryLog := u.queryLog, randomSamples := u.randomSamples } : ServiceView (keyedAsRun sets))) a b) P).trans (congrArg (fun p => ({ (stampingLate sets made).view h u with published := p } : ServiceView (keyedAsRun sets))) c)⟩
include formed
theorem stampsLate (made) : (stampingLate sets made).Asks ((last + 1) * 2 ^ 53 + 2 ^ 49) (2 ^ 49 + (5 * 2 ^ 47 + 4)) := by
  have all {a b c d} (k : (∀ kit, (indexingOf sets made kit).run.asExperimentStep.QueryBound a) ∧ (∀ c w, (modelAnew sets made c w).asExperimentStep.QueryBound b) ∧ (∀ x kit first, (bothAnew sets made x kit first).asExperimentStep.QueryBound c) ∧
      ∀ kit k m f, ((adder sets made kit).file k m f).asExperimentStep.QueryBound d) : (stampingLate sets made).Asks ((last + 1) * a + b) (c + d) :=
    ⟨fun _ _ => Ride.qb_bind (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (k.2.1 ..)) _ _ (DeterministicOracleAlgorithm.each_asks k.1), fun _ _ _ => Ride.qb_bind (fun _ => k.2.2.2 ..) _ _ (k.2.2.1 ..)⟩
  exact all (cheap formed made)
theorem keepsLateAt (made k) (m : Places sets) (l) (y : fitting keeper safeguards weights m.1 m.2 l) : taggedFitting keeper safeguards weights ((stampingLate sets made).mode k m).1 ((stampingLate sets made).mode k m).2 l :=
  (Keyed.Proof.fits (each formed m.1) (keeper.staff m.1) ..).2 y
omit formed in
theorem meekLate {tags s w a} (mild : ((keeper.bandAt tags).real fun _ _ _ => True).Mild (weights, safeguards) s w a) : Keys.Meek (keeper.lateAt safeguards weights tags) (2 * s) (s + (6 * w + 2 * a + 6)) := mild.late
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidesLateAt {batches q} (serves : keeper.Serves batches) (le : q ≤ 2 ^ 67) (tags) : ZeroKnowledgeBy (keeper.simulatorLateAt tags) (keeper.lateAt safeguards weights tags)
    (fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper safeguards weights)).told (weights, safeguards) y)) ⟨fun m => taggedFitting keeper safeguards weights m.1 m.2, batches, q, 2 ^ 64⟩ (1 / 2 ^ 131) :=
  (Star.remembered (I := taggedLate sets) (Band.late ((lendsAt keeper formed tags).1.hides (steadyAt keeper formed tags · |>.1) (firmAt keeper formed tags le_rfl).1 (x := (weights, safeguards)) (admits := fittingAt keeper safeguards weights tags) (metAt keeper safeguards weights tags)
    (goodAt keeper safeguards weights formed tags (spare := 0) serves.1 serves.2.2) ⟨(0 : Fin (last + 1))⟩ q _))).mono' (le_self_add.trans (smallUpTo serves.1 serves.2.1 le))
end Proof
open Sets.Proof
include formed
set_option maxHeartbeats 800000 in
/-- **4 under keys**, with safeguards that come later. -/
theorem Keeper.onceCompletenessLate (batches) : HoldsInEveryRun (keeper.onceLateService safeguards weights) (keeper.limits batches) (keeper.OnceServedLate safeguards weights) := by
  have added := Recast.holdsBehind (R := stampingLate sets) (same := fun _ => rfl) (kept := fun _ => id) (first := (making sets).asExperimentStep) (admits := fun m => fitting keeper safeguards weights m.1 m.2) (keepsLateAt keeper safeguards weights formed) (fun _ => rfl)
    (G := fun made h m => Sealing.Tagged (indexingOf sets made m.1) (sets m.1).named h m.2) (fun made h c p m => by rw [startedLate]; rfl)
    fun made => Keys.holds_late (K := (keeper.bandAt ((indexes sets).tags made)).real (fittingAt keeper safeguards weights _)) _ (showsAt keeper safeguards weights formed ((indexes sets).tags made) batches)
  have all := Routing.holds (I := keyedLateAsRun sets) (keeps keeper safeguards weights) (HoldsInEveryRun.onRequests (I := keyedLateAsRun sets) (change := (keeper.scores weights).tag) added fun _ _ => id)
  suffices k : HoldsInEveryRun (I := keyedLateInterface sets) _ (keeper.limits batches) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → keeper.OnceServedLate safeguards weights hash view from
    fun run h view seen => Compiler.Proof.underRule_of_found k (fun _ _ _ => id) run h view seen h rfl
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨made, m, u, ⟨⟨posts, shows⟩, tags⟩, v⟩, back⟩ := all run _ view seen
  rw [Ride.run_step, PMF.mem_support_pure_iff] at m; subst m
  replace shows := shows finds
  obtain ⟨posts', e⟩ := lateViewAt _ (endRule.on hash) u posts (by
    obtain ⟨y, -, start, each⟩ := shows
    intro b m; obtain ⟨i, m⟩ := List.getElem?_of_mem m
    obtain ⟨_, files, _, -, ⟨on, -⟩, shared, -⟩ := each i b m
    refine Eq.trans ?_ (congrArg (firstOf · b.1.1) (show y.shown.2 = _ from (congrArg (·.2) start).symm)); erw [shared]; dsimp only at on
    simp only [firstOf, on.1, on.2])
  refine ⟨posts', servedOf keeper safeguards weights formed shows tags (Eq.trans ?_ e.symm) back⟩
  exact congrArg (fun w : ServiceView (keyedLateAsRun sets) => ({ w with published := (w.published, posts') } : ServiceView (keyedAsRun sets))) v
attribute [local irreducible] ZeroKnowledgeBy in
/-- **5 under keys**, with safeguards that come later. -/
theorem Keeper.onceZeroKnowledgeLate {batches} (serves : keeper.Serves batches) :
    ZeroKnowledgeBy keeper.onceLateSimulator (keeper.onceLateService safeguards weights) (keeper.leak safeguards weights) (keeper.limits batches) (1 / 2 ^ 131 + 1 / 2 ^ 142) := by
  have := serves.1; have := serves.2.1
  have near := behindFirst keeper formed serves.1 (T := keeper.lateAt safeguards weights) (sim := keeper.simulatorLateAt) (fun x => meekLate keeper safeguards weights (mildAt keeper safeguards weights formed x serves.1))
    (limits := ⟨fun m => taggedFitting keeper safeguards weights m.1 m.2, batches, 2 ^ 64 + batches * (2 ^ 49 + (5 * 2 ^ 47 + 4)) + ((last + 1) * 2 ^ 53 + 2 ^ 49), 2 ^ 64⟩) (by show 2 * _ + (_ + batches * _ + _ + batches * _) ≤ _; omega)
    (leak := fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper safeguards weights)).told (weights, safeguards) y)) (ε := 1 / 2 ^ 131)
    (hidesLateAt keeper safeguards weights formed serves (by show _ + batches * _ + _ + _ ≤ _; omega))
  have added := Recast.hidesBehind (R := stampingLate sets) (same := fun _ => rfl) (kept := fun _ => id) (part := fun f x => (f.2.1, x.2)) (limits := ⟨fun m => taggedFitting keeper safeguards weights m.1 m.2, batches, 2 ^ 64, 2 ^ 64⟩) (admits := fun m => fitting keeper safeguards weights m.1 m.2)
    (keepsLateAt keeper safeguards weights formed) (told := fun b => PMF.pure ((keeper.band.shade (fitting keeper safeguards weights)).told (weights, safeguards) b)) (fun _ _ _ => rfl) (stampsLate formed) near
  have k := (Routing.hides (I := keyedLateAsRun sets) (keeps keeper safeguards weights) (Grading.zeroKnowledge (I := keyedLateAsRun sets) (keeper.scores weights) (limits := ⟨fun m => fitting keeper safeguards weights m.1 m.2, batches, 2 ^ 64, 2 ^ 64⟩)
    ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)).underRule endRule_rare
  rw [← leak_eq]
  exact k.mono' (more _)
end KL.Final.Sets
