-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStarOnce.lean: statements 4 and 5 under all keys for setups beside common roots, each with masters of its own. After KL/FinalStarKeyed. -/
import KL.WheelOnce
import KL.FinalStarKeyed
import KL.FinalRingOnce
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
theorem _root_.KL.Spun.Band.shaped {S : Spun p128} {X} {B : S.Band X} {H L first budget a b z o n} (good : (B.node H L first budget a).Good b z o n) : Compiler.Joint.Shaped (B.node H L first budget a) :=
  ⟨⟨good.form.draws.1, good.draw, good.form.draws.2⟩, fun m x r => have e := good.even m x r
    ⟨⟨⟨⟨⟨nofun, nofun, rfl, rfl⟩, other false false ⟨rfl, rfl⟩, e.1⟩, _, rfl, ⟨nofun, nofun, rfl, rfl⟩, other false true ⟨rfl, rfl⟩, e.2.1 _ _⟩, fun t l => ⟨rfl, rfl, rfl, fun s a b c => ⟨e.2.2 t l s a b c, rfl⟩⟩⟩, fun j y => have e := good.evenLater m x r j y
      ⟨⟨⟨⟨nofun, nofun, rfl, rfl⟩, other true false ⟨rfl, rfl⟩, fun s a b c => (e.1 s a b c).1⟩, _, rfl, ⟨nofun, nofun, rfl, rfl⟩, other true true ⟨rfl, rfl⟩, fun s a b c => (e.1 s a b c).2⟩, fun t l => ⟨rfl, rfl, rfl, fun s a b c => ⟨e.2 t l s a b c, rfl⟩⟩⟩⟩⟩
namespace Joint
variable (J : Joint)
/-- All setups have the form that keys ask, and a frame names one index. -/
def FormedOnce : Prop := (∀ i, (J.setup i).FormedOnce) ∧ ∀ i j, PublicFiles.OneIndex (J.setup i) (J.setup j)
abbrev Tags : Type := Fin J.n × Bool → Bytes
abbrev Made : Type := Fin J.n → Stamps
/-- **The first step**: each setup makes the indexes of its one-time programs. -/
def making : DeterministicOracleAlgorithm J.Made := .each fun i => (J.setup i).outer.make
def indexes : Indexes p128 (Fin J.n × Bool) := ⟨(List.finRange J.n).product [false, true], fun y => Guarded.stack (J.setup y.1).kernel y.2, fun y => (J.setup y.1).onceFrame y.2⟩
/-- The start also shows the tags and seals. -/
abbrev onceInterface : Interface := { J.keyedInterface with Published := J.interface.Published × (Fin J.n → Bool → Tag × Bytes) }
/-- Each bond or twin passes, on the files of its root and the first files and stamp of its setup. -/
def BondsPassOnce (hash : Hash) (published : J.onceInterface.Published) : Prop := ∀ e, let own := published.1.1 (J.setupOf e); let t := J.tie e; ∃ files, own.2 = [files] ∧
  let y := Star.filed (J.guard e) own.1 files (published.1.2.1 (J.rootOf e)) (published.1.2.2 e); let ids := order (J.guard e) (y.1, y.2.1.safeguardCommitment)
  (comparesOnce (J.setup (J.setupOf e)) (some t.root) (J.guard e) ids.1 ids.2 ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), published.2 (J.setupOf e) (J.guard e))).evaluate hash = true
variable {J}
section
variable (t : J.Tags) (i : Fin J.n)
abbrev bytesAt : Seal := (J.setup i).own.stamped fun guard => t (i, guard)
abbrev kernelAt : Spun p128 := (J.setup i).kernel.under ((J.setup i).names (bytesAt t i)) (bytesAt t i).batch.length
abbrev tablesAt (W : (J.setup i).kernel.Witnesses) : (kernelAt t i).Witnesses := (W.named _).tagged _
/-- The honest side under these tags, at all tables and secrets. -/
def wideAt : Star.Parts ((J.setup i).Places × Tag) ((kernelAt t i).Witnesses × (J.setup i).kernel.Secrets) (J.wheel.Drawn i × Salts) ℕ := let P := J.provider i; let W := tablesAt t i P.tables
  (((kernelAt t i).band (fun _ => W) (W, P.provers.blank) fun _ => True).node P.planned (P.plans.links (J.setup i).schedules.pair) (P.somePlaces, someTag) (J.budget i) fun _ _ => True).parts
end
def tagsOf (made : J.Made) : J.Tags := J.indexes.tags fun y => made y.1 y.2
abbrev stampingAt (made : J.Made) (i) := let s := J.setup i; let bytes := bytesAt (tagsOf made) i
  (s.sealingUnder bytes).stamped (s.kernel.indexingAt (s.names bytes) bytes.batch.length bytes.indexFrame (Proof.facts s).2.1.some) (.refl _) ℕ (s.outer.stamp (made i))
def stamping (made : J.Made) : type_of% J.adding := (Recast.all (I := Ride.Linked Unit ℕ) (fun i => (stampingAt made i).withLinks _) Beside.keyedPart).also _
theorem back (made : J.Made) : (stamping made).back = fun m => ⟨m.1, m.2.map (·.1)⟩ := rfl
variable (J) in
/-- Each setup adds the openings of its one-time indexes to its first files, makes its batch's index, and adds its openings and all seals to the files of its batches. -/
def addingOnce : Recast (J.taggedWheel.interface.also J.Made) J.interface.Mode J.onceInterface.Published J.keyedInterface.BatchFile :=
  Recast.behind stamping _ Beside.keyedPart back fun made published => (published, fun i => stampsOf (made i))
namespace Holding
variable (x : J.Holding)
abbrev taggedAt (t : J.Tags) (i) : (kernelAt t i).Witnesses × (J.setup i).kernel.Secrets := (tablesAt t i (x.routine i).tables, x.own i)
def serviceAt (t : J.Tags) : Service J.taggedWheel.interface := J.taggedWheel.service (wideAt t) (J.tie · |>.bound.wide) x.held (x.taggedAt t) x.held
def onceUnruled : Service J.onceInterface := Service.grading (I := J.onceInterface) ((Service.after J.making.asExperimentStep fun made => x.serviceAt (tagsOf made)).recast J.addingOnce :) x.labels
/-- **The service under all keys**, which first makes the indexes of the one-time programs. -/
def onceService : Service J.onceInterface := x.onceUnruled.underRule endRule
/-- **The simulator** draws IDs and samples, lays them, and adds the same on its own answers. -/
def onceSimulator : ServiceSimulator J.onceInterface (List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) := ServiceSimulator.grading (I := J.onceInterface) (J.addingOnce.simulator
  (J.indexes.simulator (I := J.taggedWheel.interface) Function.curry fun t => (J.taggedWheel.program (wideAt t) (J.tie · |>.bound.wide) x.held (x.taggedAt t) x.held).simulator.extend (Star.same _).remembering)) Member.classes
/-- As KeyedServed, by the checks under all keys. -/
def OnceServed (hash : Hash) (view : ServiceView J.onceInterface) : Prop :=
  (∀ i, (x.staff i).OnceServedWithLinks (J.budget i) (x.own i).2 (x.own i).1 hash
    (ServiceView.only (I := keyedTurns Unit) (ServiceView.without (I := (keyedTurns Unit).all fun i => Option (J.setup i).Places) { view with published := view.published.1 }) i)) ∧ J.BondsPassOnce hash view.published
end Holding
def onceDrawnBy {count} (x : Fin (count + 1) → J.Holding) (keys : Option (KeyPlan J.onceInterface.Call)) : Service J.onceInterface := Service.underRule endRule <| fromKeys keys <| drawnService fun c => (x c).onceUnruled
namespace Once
open Final.Proof Joint.Keyed
variable (formed : J.FormedOnce) (renews : J.Renews) (x : J.Holding) (t : J.Tags)
theorem keptAt [Lifetime] (q made k) : ∀ m l, (Keyed.plain (J := J)).admits m l → (Keyed.tags q).admits ((stamping made).mode k m) l | ⟨_, none⟩, _, y | ⟨_, some _⟩, _, y => y
theorem apartAt (i) : ((wideAt t i).node (J.budget i)).shape = (J.setup i).copyShape ∧ ∀ a d, Unrelated a (J.setup i).schedules.describe → ¬ ((wideAt t i).node (J.budget i)).Begins (chainInput Ride.zeros "batch" (a ++ d)) := by
  let s := J.setup i; let P := J.provider i
  refine ⟨by funext c; cases c <;> rfl, fun a d far u => (Spun.begins (S := kernelAt t i) (H := P.planned) (W := tablesAt t i P.tables) (L := P.plans.links s.schedules.pair) (first := (P.somePlaces, someTag)) (budget := J.budget i) u).elim (fun ⟨⟨m, y⟩, d', u⟩ => ?_) fun ⟨l, m, _, u⟩ => ?_⟩
  · have front (s : PublicFiles) (b : Seal) (m) : ((s.names b).describe m).take b.batch.length = b.batch := by obtain ⟨_, _, _ | _⟩ := s; exacts [List.take_length, List.take_left' rfl]
    exact far.ne d (y.1 ++ ((s.names (bytesAt t i)).describe m).drop (bytesAt t i).batch.length ++ d') ((clash u).2.trans ((congrArg (· ++ y.1 ++ _ ++ d') (front s (bytesAt t i) m)).trans (by simp only [List.append_assoc]; rfl)))
  have fit : ∀ a ∈ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"], Ride.Fit a := by simp [Ride.Fit]; decide
  obtain rfl := (Ride.chainInput_inj Ride.length_zeros Ride.length_zeros (fit _ (.head _)) (fit _ (.tail _ m)) u).2.1; simp at m
theorem makes (h) : J.making.evaluate h = Function.curry (J.indexes.made h) := funext₂ fun i g => by
  rw [making, DeterministicOracleAlgorithm.evaluate_each]
  show (Guarded.makeOnce ..).evaluate h g = _
  cases g <;> simp only [Guarded.makeOnce, Guarded.makeOne, evaluate_bind, evaluate_pure, cond_true, cond_false, apply_ite (DeterministicOracleAlgorithm.evaluate h)] <;> rfl
def Held (h : Hash) (y : J.taggedWheel.interface.Published) : Prop := ∀ e, let i := J.setupOf e; ∃ f, (y.1 i).2 = [f] ∧ f.weights.head? = some 0 ∧
  ((J.tie e).bound.wideAt fun g => (Guarded.stack (J.setup i).kernel g).bound ++ t (i, g)).Passes h (Star.filed (J.guard e) (y.1 i).1 f (y.2.1 (J.rootOf e)) (y.2.2 e))
set_option maxHeartbeats 800000 in
theorem start (hash) : (x.serviceAt t).Begins (endRule.on hash) fun _ y => Held t (endRule.on hash) y := by
  let z := J.taggedWheel.hands (wideAt t) (J.tie · |>.bound.wide) x.held (x.taggedAt t) x.held; let h := endRule.on hash
  have made i (r : J.wheel.Drawn i × Salts) : let T := kernelAt t i; let s := (drawString T.index.pieces).evaluate h; let c := (T.workers (J.provider i).planned (x.taggedAt t i).1 T.bareKinds id id).committers (x.own i) r.1
      (Ride.released ((wideAt t i).node (J.budget i)).honest (x.taggedAt t i) r).evaluate h = ((T.stack _ c false s r.2).evaluate h, (T.stack _ c true s (upper r.2)).evaluate h) := Ride.release_at (P := (kernelAt t i).firstAt _ ((J.provider i).somePlaces, someTag)) rfl _ _
  intro a m e
  obtain ⟨f, u, v⟩ := Star.begins_pass z J.guard (fun _ => rfl) (fun _ _ => trivial) h
    (Q := fun e y => let i := J.setupOf e; ((J.tie e).bound.wideAt fun g => (Guarded.stack (J.setup i).kernel g).bound ++ t (i, g)).Passes h y) (fun e r m d o u v => by
      let i := J.setupOf e; let P := J.provider i
      have p := Bound.passesBy (J.tie e).bound (J.tie (J.maker (J.rootOf e))).bound (J.same e) (fun g => (Guarded.stack (J.setup i).kernel g).bound ++ t (i, g)) (J.setup i).kernel.describe (Final.Proof.ready P).2.plans P.meets.totals (x := x.held e) (x.routine i).meets.1
        (x' := x.held _) (x.rows e) hash (x.held _) (x.held e, fun _ _ => 0, fun _ _ => 0) (A := (wideAt t i).node (J.budget i)) (z := x.taggedAt t i) (r' := r) r d o ⟨salts_full (x := CodeToy.uniform _) (fun _ => trivial) m, u, v⟩ rfl rfl (heq_of_eq ((made i r).trans (by computes)))
      exact cast (by computes) p) a m e
  obtain ⟨_, u', v'⟩ := Star.begins_pass z (fun _ => false) (fun _ => rfl) (fun _ _ => trivial) h (Q := fun _ y => y.2.1.weights.head? = some 0)
    (fun e r _ _ _ _ _ => (congrArg (·.1.weightsFile.head?) (made _ r)).trans (Committed.release_mark (Name := ℕ) _ _ fun _ _ _ => rfl)) a m e
  cases u.symm.trans u'; exact ⟨f, u, v', v⟩
include formed
theorem readyAt (i) : type_of% (Spun.readyTagged ((J.setup i).names (bytesAt t i)) (bytesAt t i).batch.length (checked (J.setup i).accepted).1 (plannedAll (x.staff i)).1 (ownMeets (x.staff i) (x.routine i)) (formed.1 i).1 (Final.Keyed.Proof.plansFree (x.staff i))) :=
  Spun.readyTagged _ _ (checked (J.setup i).accepted).1 (plannedAll (x.staff i)).1 (ownMeets (x.staff i) (x.routine i)) (formed.1 i).1 (Final.Keyed.Proof.plansFree (x.staff i))
theorem good : J.indexes.Good := ⟨fun y => List.mem_product.2 ⟨List.mem_finRange _, by cases y.2 <;> simp⟩, fun y => (formed.1 y.1).2.1.1 y.2, fun y z => formed.2 y.1 z.1 y.2 z.2⟩
theorem addsAt (made : J.Made) : (stamping made).Asks (J.n * (2 ^ 48 + 2 ^ 49)) (5 * 2 ^ 47 + 4) :=
  have k := Recast.Asks.all (I := Ride.Linked Unit ℕ) (part := Beside.keyedPart) (R := fun i => (stampingAt made i).withLinks (List ProofFiles)) (a := 2 ^ 48 + 2 ^ 49) (b := 5 * 2 ^ 47 + 4) fun i => let c := checked (J.setup i).accepted
    (Sealing.stamped_asks (Spun.addsAt _ _ c.1 (formed.1 i).1 _ _ c.2.1) ((PublicFiles.cheap (formed.1 i) (J.setup i).accepted).2 (made i))).withLinks _; ⟨fun c p => k.1 c p.1, k.2⟩
theorem fitAt : J.taggedWheel.Fit (wideAt t) (x.taggedAt t) x.held := fun e => ⟨x.rows e, fun h => by
  let i := J.setupOf e; let P := J.provider i
  obtain ⟨c, k, o⟩ := readyAt formed x t i
  exact Spun.Band.shown (B := (kernelAt t i).band (fun _ => tablesAt t i P.tables) (x.taggedAt t i) fun _ => False) (L := P.plans.links (J.setup i).schedules.pair) (budget := J.budget i) (admits := fun _ _ => True) (P.somePlaces, someTag) c.passes (Spun.settled c) k.plans
    ⟨nofun, o.less nofun, _, k.meets.totals⟩ (.inr rfl) h⟩
include renews
theorem shows [Lifetime] : HoldsInEveryRun (x.serviceAt t) (Keyed.tags (2 ^ 64)) fun h u => (∀ i, let P := x.staff i; let v := ServiceView.only (I := Ride.Linked Unit ℕ) u.without i
      (SearchesFind h → (kernelAt t i).Shows P.planned (tablesAt t i P.tables) (P.plans.links (J.setup i).schedules.pair) (P.somePlaces, someTag) P.trees (x.own i) (J.budget i) h v) ∧ KL.Keyed.Lies v) ∧ ∀ hash, endRule.on hash = h → Held t h u.published := by
  let s i := let P := x.staff i; let W := tablesAt t i (x.routine i).tables
    (((kernelAt t i).dressed P.planned W (P.somePlaces, someTag) P.trees).linkingService ((kernelAt t i).later P.planned W (P.plans.links (J.setup i).schedules.pair) (P.somePlaces, someTag) P.trees) (x.own i)).within (J.budget i)
  obtain ⟨more, e⟩ : ∃ more, x.serviceAt t = (Service.all (I := Ride.Linked Unit ℕ) s).also more :=
    ⟨fun state => (J.taggedWheel.star (wideAt t) (J.tie · |>.bound.wide) x.held).files (J.taggedWheel.hands (wideAt t) (J.tie · |>.bound.wide) x.held (x.taggedAt t) x.held) fun i => (state.1 i).2.2.1, rfl⟩
  have k := start x t
  rw [e] at k ⊢
  suffices each : ∀ i, HoldsInEveryRun (s i) (Limits.withLinks ⟨((J.provider i).tables.admits ·.1), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) fun h v => let P := x.staff i
      (SearchesFind h → (kernelAt t i).Shows P.planned (tablesAt t i P.tables) (P.plans.links (J.setup i).schedules.pair) (P.somePlaces, someTag) P.trees (x.own i) (J.budget i) h v) ∧ KL.Keyed.Lies v from
    holds_also (more := more) (Q := fun h _ y => ∀ hash, endRule.on hash = h → Held t h y) (holds_together (I := Ride.Linked Unit ℕ) (M := fun i => Option ((J.setup i).Places × Tag)) each) (by rintro _ a m hash rfl; exact k hash a m)
  intro i
  obtain ⟨c, p, o⟩ := readyAt formed x t i
  obtain ⟨⟨-, links, -, light, -⟩, -⟩ := links_plain (S := (J.setup i).kernel) (planned (x.staff i)) (renews i).1 rfl rfl rfl (renews i).2.2.2 0 0
  exact (Spun.Own.servesInRuns (S := kernelAt t i) _ _ c.passes p.plans (PairLinks.passes_named _ _ links) (Spun.settled c) o p.meets.totals ⟨fun s => (c.forces s).2.2, c.blind⟩ p.sizes.2
    (fun b => Pair.toils_named (S := (J.setup i).kernel.atLink.toPair) _ _ (light b)) _ _ _ _).both (KL.Keyed.lies Spun.onCopies _ _)
set_option maxHeartbeats 1600000 in
theorem found [Lifetime] : HoldsInEveryRun x.onceUnruled J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → x.OnceServed hash view := by
  let N (made : J.Made) i := let s := J.setup i; let bytes := bytesAt (tagsOf made) i; s.kernel.indexingAt (s.names bytes) bytes.batch.length bytes.indexFrame (Proof.facts s).2.1.some
  have added := Recast.holdsBehind (R := stamping) (same := back) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (first := J.making.asExperimentStep) (limits := Keyed.tags (2 ^ 64)) (admits := (Keyed.plain (J := J)).admits) (keptAt _) (fun _ => rfl)
    (G := fun y h m => ∀ u ∈ m.2, Sealing.Tagged (N y m.1) (.refl _) h u)
    (by
      rintro y h c p ⟨i, _ | m⟩ _ ⟨⟩
      simp only [stamping, Recast.also, Recast.all, DeterministicOracleAlgorithm.evaluate_each]
      exact Outer.tagged_mode ..) fun y => shows formed renews x (tagsOf y)
  rintro run _ view seen finds hash rfl
  obtain ⟨y, m, u, ⟨⟨shows, bonds⟩, tags⟩, v⟩ := HoldsInEveryRun.onRequests (I := J.onceInterface) (change := x.labels.tag) (admits := J.limits.admits) added (graded x) run _ view seen
  obtain rfl : y = J.making.evaluate (endRule.on hash) := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m)
  let made := J.making.evaluate (endRule.on hash); let w := (stamping made).view (endRule.on hash) u
  have own i : made i = (J.setup i).outer.make.evaluate (endRule.on hash) := congrFun (DeterministicOracleAlgorithm.evaluate_each ..) i
  have same : view.published = (w.published, fun i => stampsOf (made i)) := congrArg (·.published) v
  have first i : w.published.1 i = let c := (u.published.1 i).1; let f := (u.published.1 i).2.headD CodeToy.Argument.noFiles
      (c, (u.published.1 i).2.map (newly (((J.setup i).outer.paste (made i) (c, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate (endRule.on hash)))) := by
    simp only [w, Recast.view, stamping, Recast.also, Recast.all, DeterministicOracleAlgorithm.evaluate_each]
    exact congrArg (fun k => (_, List.map (newly (Prod.snd k)) _)) (Outer.started ..)
  refine ⟨fun i => ?_, fun e => ?_⟩; swap
  · obtain ⟨f, a, zero, b⟩ := bonds hash rfl e
    rw [same]; dsimp only; rw [first, a]
    have k := (J.tie e).bound.takesOnce (formed.1 _) (hash := hash) (c := (u.published.1 (J.setupOf e)).1) (files := f) (root := u.published.2.1 (J.rootOf e)) (file := u.published.2.2 e)
    dsimp only at k; erw [← own] at k
    exact ⟨_, rfl, k b zero _ rfl (J.tie e).accepted⟩
  let s := J.setup i; let P := x.staff i; let a := (x.own i).1; let g := (x.own i).2; let change := (s.kernel.scores P.firstClass a).tag; let bytes := bytesAt (tagsOf made) i
  generalize o : ServiceView.only (I := keyedTurns Unit) (ServiceView.without (I := (keyedTurns Unit).all fun i => Option (J.setup i).Places) { view with published := view.published.1 }) i = mine
  have e : mine.onRequests change = ((stampingAt made i).withLinks _).view (endRule.on hash) (u.without.only i) := o ▸
    (ServiceView.only_onRequests (I := keyedTurns Unit) x.labels.tag _ i).trans ((congrArg (fun w : ServiceView J.onceInterface => ServiceView.only (I := keyedTurns Unit) (ServiceView.without (I := (keyedTurns Unit).all fun i => Option (J.setup i).Places) { w with published := w.published.1 }) i) v).trans
      (Recast.only_view (I := Ride.Linked Unit ℕ) (T := fun i => Option ((J.setup i).Places × Tag)) (R := fun i => (stampingAt made i).withLinks _) (part := Beside.keyedPart) (fun _ => funext fun | none | some (.inl _) | some (.inr _) => rfl) _ u.without i))
  let L := P.plans.links s.schedules.pair; let one := (P.somePlaces, someTag)
  have k := Sealing.serves (T := Spun.dressedTypes (s.kernel.tagged 0) P.planned) (honest := s.kernel.dressedTagged P.planned P.tables one P.trees (s.names bytes) bytes.batch.length) (later := s.kernel.laterTagged P.planned P.tables L one P.trees (s.names bytes) bytes.batch.length) (x := (a, g))
    (X := s.sealingUnder bytes) (N := N made i) (relation := s.kernel.relation a) (right := (s.kernel.IsRight · a.1 g.1)) (slots := fun _ => s.schedules.slots)
    (Spun.linkedTagged s.kernel _ _ L one _ _ _) (Spun.honestAt _ _ (formed.1 i).1 _ _ _) (fun _ => ⟨rfl, rfl, rfl⟩) (u := u.without.only i) (fun y m => by
      obtain ⟨b, n, c⟩ := List.mem_filterMap.1 m
      split at c <;> cases c
      obtain ⟨⟨_, _⟩, _⟩ := b; cases ‹_ = i›; exact tags _ n) ((shows i).1 finds)
  obtain ⟨first, m, a', b, c, d⟩ := (congrArg _ e).mpr (Outer.serves (Eq.mpr (congrArg (fun z => s.outer.Bridges (s.sealingUnder (s.stamped s.own z)) (s.outer.stamp z) (endRule.on hash)) (own i)) (PublicFiles.bridged (formed.1 i) _)) ((shows i).1 finds).choose_spec.2.2.1 (shows i).2 k)
  obtain ⟨u₁, u₂, u₃⟩ := untagged (I := keyedBatches s.Places) change mine
  refine ⟨first, m, Final.Once.Proof.opensOwn (made := made i) (opens_under P _ ⟨a'.1.imp fun _ a m => a (m, someTag), fun m => a'.2 (m, someTag)⟩), fun t y e => ?_, fun t p f own more e => u₃ ▸ c t p f _ _ (List.getElem?_map.trans (congrArg _ e)),
    Final.Once.Proof.batches P (Final.Once.Proof.batchesBy P (fun m r => ?_) (u₂ ▸ d))⟩
  · have := b t _ (List.getElem?_map.trans (congrArg _ e)); erw [u₁] at this; simpa only [List.forall_mem_map] using this
  · exact congrArg (fun f : ClientRequest → Option ℕ => withClass ((f r).getD 0) r) (congrFun₂ (score_eq P) a m)
set_option maxHeartbeats 800000 in
theorem hiddenAt [Lifetime] (room : J.HasRoom) (standIn : J.Holding) : let s := x.serviceAt t
    (Timid s ∧ s.start.QueryBound (2 ^ 61) ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound (2 ^ 55)) ∧ ∀ i y, (s.part σ i y).QueryBound 0) ∧ s.AsksAtMost (2 ^ 61) (2 ^ 53 + 2 ^ 48) 0 ∧
    ZeroKnowledgeBy ((J.taggedWheel.program (wideAt t) (J.tie · |>.bound.wide) standIn.held (standIn.taggedAt t) standIn.held).simulator.extend (Star.same _).remembering) s
      (leakOfAll (M := fun i => Option ((J.setup i).Places × Tag)) fun i => leakWithLinks fun b => (J.setup i).kernel.tells (x.routine i).tables (x.own i) ⟨b.mode.1, b.members⟩)
      (Keyed.tags (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 16 * (2 ^ 48 + 2 ^ 49) + 2 ^ 48)) (Lifetime.square / 2 ^ 168 - (1 / 2 ^ 143 + 1 / 2 ^ 250)) := by
  choose places wide fits using room.setups
  have node i := by
    let s := J.setup i; let P := J.provider i
    obtain ⟨c, k, o⟩ := readyAt formed x t i; obtain ⟨-, -, o'⟩ := readyAt formed standIn t i
    have guess := (honest_plain (S := s.kernel) (planned P) rfl rfl rfl).2.2.1
    obtain ⟨⟨-, u, v, -, y⟩, -⟩ := links_plain (S := s.kernel) (planned P) (renews i).1 rfl rfl rfl (renews i).2.2.2 0 0
    obtain ⟨-, -, -, start⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 (renews i).1).2
    exact And.intro (Spun.Band.nodeGood (B := (kernelAt t i).band (fun _ => tablesAt t i P.tables) (standIn.taggedAt t i) (· = x.taggedAt t i)) (budget := J.budget i) (admits := (P.tables.admits ·.1)) (P.somePlaces, someTag) c.passes (Spun.settled c) k.plans
      ⟨by rintro _ rfl; exact o, o'.less nofun, _, k.meets.totals⟩ k.sizes.1 k.hopes k.overflow guess ⟨(wide i).1, fits i⟩ (PairLinks.passes_named _ _ u) (Spun.hopes_named v _) y
      (add_le_add (efforts P).2 start) (renews i).2.1) (And.intro (Eq.refl (x.taggedAt t i)) (And.intro (renews i).2.2.1 (nodeFacts (provider := P) _ (x.own i) (renews i) (wide i).1 (fits i)).2.1))
  exact Wheel.hidesOnce (J := J.taggedWheel) (P := wideAt t) J.makes (fun e => (J.same e).2) room.few (fun i => (wide i).2) room.roots (fun i => (apartAt t i).1) (fun e i d => (apartAt t i).2 _ d (room.apart e i)) (fitAt formed x t) (fitAt formed standIn t)
    (V := fun i => (· = x.taggedAt t i)) (fits := fun i => ((J.provider i).tables.admits ·.1)) node fun i => by have k := Spun.Band.shaped (node i).1.some; exact k
omit t
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
theorem hidden [Lifetime] (room : J.HasRoom) (standIn : J.Holding) : x.onceUnruled.AsksAtMost (2 ^ 62) (2 ^ 54) 0 ∧ ZeroKnowledgeBy standIn.onceSimulator x.onceUnruled x.leak J.limits (Lifetime.square / 2 ^ 168 - (1 / 2 ^ 143 + 1 / 2 ^ 250) + 1 / 2 ^ 143) := by
  have k t := hiddenAt formed renews x t room standIn
  have n := room.few.1; have := Lifetime.most
  have more made : (stamping (J := J) made).Asks (16 * (2 ^ 48 + 2 ^ 49)) (5 * 2 ^ 47 + 4) := ⟨fun c p => ManyProofsKit.qb_mono (by omega) ((addsAt formed made).1 c p), (addsAt formed made).2⟩
  let told := leakOfAll (M := fun i => Option (J.setup i).Places) fun i => leakWithLinks ((J.setup i).kernel.tells (x.routine i).tables (x.own i))
  have seam := Indexes.hides (good formed) ((List.length_product ..).trans_le (by rw [List.length_finRange]; show J.n * 2 ≤ _; omega)) makes (T := x.serviceAt) (t := fun made => x.serviceAt (tagsOf made)) (fun _ => rfl)
    (fun t => (k t).1.1) (fun t => (k t).1.2) (limits := Keyed.tags (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 16 * (2 ^ 48 + 2 ^ 49))) (by show 2 ^ 61 + (_ + _ + _ + Lifetime.turns * 2 ^ 55) ≤ _; omega) fun t => (k t).2.2
  have added := Recast.hidesBehind (R := stamping) (same := back) (part := Beside.keyedPart) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (limits := Keyed.tags (2 ^ 64)) (admits := (Keyed.plain (J := J)).admits)
    (told := told) (keptAt _) (fun | _, _, ⟨⟨_, none⟩, _⟩ | _, _, ⟨⟨_, some _⟩, _⟩ => rfl) more seam
  have leak : x.leak = x.labels.leak told := funext fun b => by
    have := leak_eq (x.staff b.mode.1) (x.own _).2 (x.own _).1; rw [← ownTells (x.staff _) (x.routine _)] at this
    exact (congrFun this ⟨b.mode.2, b.members⟩).symm
  have first : J.making.asExperimentStep.QueryBound (J.n * 2 ^ 42) := DeterministicOracleAlgorithm.each_asks fun i => (PublicFiles.cheap (formed.1 i) (J.setup i).accepted).1
  have asks := Recast.asks (I := J.taggedWheel.interface.also J.Made) (R := J.addingOnce) (Recast.Asks.behind (R := stamping) (same := back) more) (Service.AsksAtMost.after first fun made => (k (tagsOf made)).2.1)
  rw [leak]
  exact ⟨asks_more (Guarded.asks_change asks _) (by omega) (by norm_num), Grading.zeroKnowledge (I := J.onceInterface) x.labels (limits := Keyed.plain) ⟨rfl, rfl, rfl, graded x⟩ (fun _ _ _ _ _ => trivial) added⟩
end Once
end Joint
/-- **4 and 5 under common roots and all keys, with rules of one's own**, fixed or drawn. Any holding stands in. -/
theorem servesUnderRootsOnce [Lifetime] {J : Joint} (formed : J.FormedOnce) (renews : J.Renews) (room : J.HasRoom) (standIn x : J.Holding) :
    (HoldsInEveryRun x.onceService J.limits x.OnceServed ∧ ZeroKnowledgeBy standIn.onceSimulator x.onceService x.leak J.limits (Lifetime.square / 2 ^ 168)) ∧
    ∀ count (drawn : Fin (count + 1) → J.Holding) keys, (∀ c, (drawn c).leak = x.leak) → HoldsInEveryRun (Joint.onceDrawnBy drawn keys) J.limits (fun hash view => ∃ c, (drawn c).OnceServed hash view) ∧
      ZeroKnowledgeBy standIn.onceSimulator (Joint.onceDrawnBy drawn keys) x.leak J.limits (Lifetime.square / 2 ^ 168 + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have back : (Lifetime.square / 2 ^ 168 - (1 / 2 ^ 143 + 1 / 2 ^ 250) + 1 / 2 ^ 143 + 1 / 2 ^ 250 : ℝ≥0∞) ≤ Lifetime.square / 2 ^ 168 := by rw [add_assoc]; exact (tsub_add_cancel_of_le (by over_turns)).le
  ⟨⟨fun run h view seen => Compiler.Proof.underRule_of_found (Joint.Once.found formed renews x) (fun _ _ _ => id) run h view seen h rfl, fun run => ((Joint.Once.hidden formed renews x room standIn).2.underRule endRule_rare run).imp_left (·.trans back)⟩,
    fun _ drawn keys one => ⟨keyed_holds (I := J.onceInterface) keys (fun _ _ _ => id) fun c run h view seen finds hash e => ⟨c, Joint.Once.found formed renews (drawn c) run h view seen finds hash e⟩,
      undrawn (keyed_hides (I := J.onceInterface) keys (fun c => one c ▸ Joint.Once.hidden formed renews (drawn c) room standIn) back (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 62) (b := 2 ^ 54) (by omega) (by omega)))⟩⟩
/-- **4 and 5 for setups beside common roots, under all keys**, where the setups have the form that keys ask, at turns^2 / 2^168. -/
theorem setupsServeBesideRootsOnce [Lifetime] {last} (setup : Fin (last + 1) → Setup) (formed : (∀ i, (setup i).FormedOnce) ∧ ∀ i j, PublicFiles.OneIndex (setup i) (setup j)) (plans : _ → Scrolls) (report : _ → Klp.Report) (runs : ∀ i, (report i).yes ∧ ∃ pin texts statement tokens veil, (setup i).Read pin texts statement tokens ∧
      Klp.checks (setup i).certificates (setup i).oneTimeNames (setup i).batchNames (plans i) veil statement tokens pin texts = some (report i))
    (twins : Twins (last + 1)) {rooms} (yes : twins.Checked setup plans rooms) (some : yes.Level ∨ ∀ i, Nonempty (setup i).Weights) (budget : _ → LinkBudget) (within : ∀ i, (budget i).links ≤ min (report i).links (2 ^ 15) ∧ (budget i).batches ≤ min (report i).serves (yes.served i)) :
    ∃ provider tie same, ((∀ i, (provider i).plans = plans i) ∧ ∀ e, (tie e).root = twins.root e ∧ (tie e).plans = twins.plans e) ∧
    let J : Joint := ⟨_, twins.roots, twins.count, setup, provider, budget, twins.memberOf, twins.rootOf, fun _ => false, tie, twins.maker, twins.makes, same⟩
    (yes.Level → Nonempty J.Holding ∧ ∀ (weights : (setup 0).Weights) (safeguard : ∀ i, (setup i).Safeguard), ∃ x : J.Holding, ∀ i, (x.own i).1.1 = weights.1 ∧ (x.own i).2 = safeguard i) ∧
    ∀ standIn x : J.Holding, (HoldsInEveryRun x.onceService J.limits x.OnceServed ∧ ZeroKnowledgeBy standIn.onceSimulator x.onceService x.leak J.limits (Lifetime.square / 2 ^ 168)) ∧
      ∀ count (drawn : Fin (count + 1) → J.Holding) keys, (∀ c, (drawn c).leak = x.leak) → HoldsInEveryRun (Joint.onceDrawnBy drawn keys) J.limits (fun hash view => ∃ c, (drawn c).OnceServed hash view) ∧
        ZeroKnowledgeBy standIn.onceSimulator (Joint.onceDrawnBy drawn keys) x.leak J.limits (Lifetime.square / 2 ^ 168 + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  obtain ⟨⟨round, few⟩, flat, bound⟩ := yes.gives
  have each i : ∃ P : Provider (setup i), P.plans = plans i ∧ P.Renews (budget i) := by
    obtain ⟨said, _, _, _, _, _, read, run⟩ := runs i; have k := plansChecker_givesProvider (setup i) read run said
    obtain ⟨w⟩ := some.elim (fun y => (((nothingIsEmpty (setup i)).2.2.2.2.2 _ k.1.1).2.1 0 (nothingIsEmpty _).2.2.1 ((flat y).1.free i 0)).nonempty) (· i)
    obtain ⟨P, a, -, -, -, b⟩ := k.2.1 w fun _ => []
    exact ⟨P, a, b _ (within i).1 (le_min_iff.1 (within i).2).1⟩
  choose provider planned renews using each
  obtain rfl : plans = (provider · |>.plans) := (funext planned).symm
  have joined e : ∃ t : Tied (provider (twins.memberOf e)) false, t.root = twins.root e ∧ t.plans = twins.plans e := let ⟨t, k⟩ := bound e; let ⟨rows, equal⟩ := t.rows; ⟨{ t with rows, equal }, k⟩
  choose tie is using joined
  obtain ⟨same, room⟩ := checkedJoint twins.memberOf twins.rootOf (fun _ => false) twins.maker twins.makes (yes.stand · |>.seat.pin) (yes.line · |>.strap.plan) provider budget tie (rooms := rooms)
    (by simp only [Tied.both, is]; exact round) fun i => by simp only [Tied.both, is]; exact (le_min_iff.1 (within i).2).2.trans (few i)
  refine ⟨provider, tie, same, ⟨fun _ => rfl, is⟩, ?_⟩
  intro J
  have held (level : yes.Level) (w : (setup 0).Weights) (s : ∀ i, (setup i).Safeguard) : ∃ x : J.Holding, ∀ i, (x.own i).1.1 = w.1 ∧ (x.own i).2 = s i := by
    obtain ⟨one, pairs⟩ := flat level; obtain ⟨all, e⟩ := one.spread 0 w
    refine ⟨Joint.Secrets.holding ⟨fun i => (all i, s i), fun j => (tie (twins.maker j)).rows (all _, s _), fun a => ?_⟩ fun i => ⟨(provider i).tables, (provider i).meets, rfl, rfl⟩, fun i => ⟨e i, rfl⟩⟩
    have k := (tie (twins.maker (twins.rootOf a))).equal (all _, s _); have h : (tie a).root.half false = (tie _).root.half false := congrArg (·.1) (same a).2
    exact ⟨h ▸ k.1, show Bond.Equal (tie a).root.pairs (all _).1 _ by have := k.2; rw [(is _).1, e] at this ⊢; exact pairs a ▸ this⟩
  exact ⟨fun level => ⟨(held level (provider 0).tables.model.blank (provider · |>.tables.blank)).nonempty, held level⟩, servesUnderRootsOnce (J := J) formed renews room⟩
end KL.Final
