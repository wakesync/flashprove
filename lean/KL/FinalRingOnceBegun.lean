-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRingOnceBegun.lean: 4 and 5 of KL/FinalRingBegun under keys for batches and one-time files: kits, masters, roots and twins are made at any turn, and a kit makes all its indexes at its first turn. After KL/FinalRingKeyedBegun and KL/OnceBegun. -/
import KL.FinalRingOnceShown
import KL.FinalRingKeyedBegun
import KL.OnceBegun
noncomputable section
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride Function
open Kits (together)
open scoped Classical
/-- The same service, with its first files in another shape. -/
def Service.reshaped {I : Interface} {Y : Type} (g : I.Published → Y) (s : Service I) : Service { I with Published := Y } := { s with start := s.start.bind fun y => .done (y.1, g y.2.1, y.2.2) }
def Coming.Fills.reshaped {I : Interface} {ι X Y : Type} [Inhabited I.Package] [Nonempty X] {see : I.Published → List I.BatchFile → ι → X} {h s core make} (F : Coming.Fills see h s core make) (g : I.Published → Y) {see' : Y → List I.BatchFile → ι → X} (back : ∀ p, see' (g p) = see p) :
    Coming.Fills (I := { I with Published := Y }) see' h (s.reshaped g) core make where
  rest σ := (F.rest σ).map fun z => (g z.1, z.2)
  ok := F.ok
  start G := by
    simp only [Service.reshaped, run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
    exact F.start fun c z => G c (g z.1, z.2)
  batch σ past k m l G := by simp only [PMF.bind_map]; exact F.batch σ past k m l fun a b z => G a b (g z.1, z.2)
  made σ past k i G := by simp only [PMF.bind_map, comp_def, back]; exact F.made σ past k i fun a z => G a (g z.1, z.2)
  part σ past k t a G := by simp only [PMF.bind_map]; exact F.part σ past k t a fun b z => G b (g z.1, z.2)
  started := F.started
  kept := F.kept
namespace Recast
variable {n : ℕ} {I : Interface} {T M : Fin n → Type} {P F N Z K X : Type} (make : Fin n → DeterministicOracleAlgorithm Z) (s : ∀ i, Z → Service (I.moded (T i))) (R : ∀ i, Z → Recast (I.moded (T i)) (M i) P F)
  (back : ∀ i, T i → M i) (part : F → I.Part → I.Part) (same : ∀ i z, (R i z).back = back i) (a : ∀ i z, N → RandomizedOracleAlgorithm (Commitment × I.Published × (s i z).State)) (mark : Z → K)
abbrev eachMarked (i) : Recast ((I.also Z).moded (T i)) (M i) (P × K) F := behind (R i) (back i) part (same i) fun z p => (p, mark z)
abbrev markedKit (change : (Σ i, M i) → ClientRequest → ClientRequest) (i) : Service ((I.as Unit (P × K) F).moded (M i)) := ((eachAfter make s i).recast (eachMarked R back part same mark i)).onRequests fun m => change ⟨i, m⟩
def marksApart (p : (Fin n → Commitment × P × K) × X) : ((Fin n → Commitment × P) × X) × (Fin n → K) := ((fun i => ((p.1 i).1, (p.1 i).2.1), p.2), fun i => (p.1 i).2.2)
theorem behind_also (draw : RandomizedOracleAlgorithm N) (route) (change : (Σ i, M i) → ClientRequest → ClientRequest) (more : ∀ y : Fin n → Z, (∀ i, (s i (y i)).State) → RandomizedOracleAlgorithm X) {back' same'} :
    let J : Interface := { ((I.as Unit P F).all M).also X with Published := ((Fin n → Commitment × P) × X) × (Fin n → K) }
    let A : Service (KL.naming J) := (Service.reshaped marksApart (KL.routed (I := ((I.as Unit (P × K) F).all M).also X) route ((together (I := I.as Unit (P × K) F) draw (markedKit make s R back part same mark change)
        fun i ν => outset (I := I.also Z) (eachMarked R back part same mark) (firstThen make s a i ν)).also fun state => more (fun i => (state.1 i).2.2.1) fun i => (state.1 i).2.2.2)))
    let B := (KL.routed (I := J) route (((Service.after (DeterministicOracleAlgorithm.each make).asExperimentStep fun y => (together draw (fun i => s i (y i)) fun i => a i (y i)).also fun state => more y state.1).recast
        (behind (fun y : Fin n → Z => (all (fun i => R i (y i)) part).also X) back' part same' fun y p => (p, fun i => mark (y i)))).onRequests change))
    A.Same B := by
  intro J A B h scheduler adversary k
  rw [World.experiment_at, World.experiment_at]
  suffices alike : Drawn.Alike (A.world.at h) (B.world.at h) (fun x z => ∃ (y : Fin n → Z) (k : ∀ i, (R i (y i)).Known) (files : List F) (σ : ∀ i, (s i (y i)).State) (who : List (Fin n)),
    x = (fun i => (⟨y i, k i⟩, own i who files, ⟨y i, σ i⟩), who) ∧ z = (⟨y, k⟩, files, ⟨y, σ, who⟩) ∧ who.length = files.length) fun _ => True from alike.start _ _ fun c p x y r => alike.steps (fun _ _ _ => trivial) _ _ _ x y r
  refine ⟨fun U G next => ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · let y i := (make i).evaluate h
    have e ν := Star.each_map (h := h) (h' := h) (f := fun i => a i (y i) ν) (g := fun i => outset (I := I.also Z) (eachMarked R back part same mark) (firstThen make s a i ν))
      (fun i x => let k := ((R i (y i)).start x.1 x.2.1).evaluate h; (x.1, ((R i (y i)).shows x.2.1 k, mark (y i)), ⟨y i, k⟩, [], ⟨y i, x.2.2⟩)) fun i => by
        simp only [outset, firstThen, behind, run_bind, run_step, PMF.pure_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, evaluate_bind, evaluate_pure]; rfl
    simp only [A, B, World.at, Service.world, Service.reshaped, KL.routed, Kits.together, Service.onRequests, Service.recast, Service.after, Service.also, also, all, behind, bind, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.bind_map, DeterministicOracleAlgorithm.evaluate_each]
    refine congrArg _ (funext fun ν => (congrArg (PMF.bind · _) (e ν)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun x => congrArg (PMF.bind ((more y fun i => (x i).2.2).run h)) (funext fun f => ?_)))))
    let k i := ((R i (y i)).start (x i).1 (x i).2.1).evaluate h
    have b : DeterministicOracleAlgorithm.evaluate h ((DeterministicOracleAlgorithm.each fun i => (R i (y i)).start (x i).1 (x i).2.1).bind fun u => pure (⟨y, u⟩ : Σ y : Fin n → Z, ∀ i, (R i (y i)).Known)) = ⟨y, k⟩ := by
      rw [through_evaluate_bind, DeterministicOracleAlgorithm.evaluate_each]; rfl
    refine (next _ _ _ _ ⟨y, k, [], _, [], rfl, rfl, rfl⟩).trans (.symm ?_)
    exact congrArg (fun w : Σ y : Fin n → Z, ∀ i, (R i (y i)).Known => G (default, ((fun i => ((x i).1, (R i (w.1 i)).shows (x i).2.1 (w.2 i)), f), fun i => mark (w.1 i)), w, [], ⟨y, fun i => (x i).2.2, []⟩)) (b : _ = ⟨y, k⟩)
  · rintro _ _ x U G ⟨y, k, files, σ, who, rfl, rfl, e⟩ next; exact (PMF.pure_bind ..).trans ((next _ _ _ ⟨y, k, files, σ, who, rfl, rfl, e⟩).trans (PMF.pure_bind ..).symm)
  · rintro _ _ b U G - ⟨y, k, files, σ, who, rfl, rfl, e⟩ next
    simp only [A, B, World.at, Service.world, Service.reshaped, KL.routed, Kits.together, Service.all, Service.onRequests, Service.recast, Service.after, Service.also, also, all, behind, bind, pure, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind]
    refine congrArg _ (funext fun z => next _ _ _ ⟨y, k, _, _, _, Prod.ext (funext fun j => ?_) rfl, rfl, by simpa using e⟩)
    dsimp only; rw [own_more e]
    by_cases c : j = (route b.mode (b.members.map (·.1))).1
    · subst c; simp; try rfl
    · simp [c, Ne.symm c]; try rfl
  · rintro _ _ t ask U G ⟨y, k, files, σ, who, rfl, rfl, e⟩ next
    simp only [A, B, World.at, Service.world, Service.reshaped, KL.routed, Kits.together, Service.all, Service.onRequests, Service.recast, Service.after, Service.also, also, all, behind, bind]
    cases u : who[t]? with
    | none =>
      simp only [Option.elim_none, run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, Option.map_none, Option.bind_fun_none]
      exact next _ _ _ ⟨y, k, files, σ, who, rfl, rfl, e⟩
    | some i =>
      simp only [Option.elim_some, run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, own_at u]
      refine congrArg _ (funext fun z => next _ _ _ ⟨y, k, _, _, _, Prod.ext (funext fun j => ?_) rfl, rfl, e⟩)
      by_cases c : j = i
      · subst c; simp; try rfl
      · simp [c]; try rfl
variable {make s R back part same a mark} in
theorem marked_few {b c d e} (m : ∀ i, (make i).asExperimentStep.QueryBound b) (k : ∀ i z, (∀ ν, (a i z ν).QueryBound c) ∧ ∀ σ, (∀ m l, ((s i z).batch σ m l).QueryBound c) ∧ ∀ t y, ((s i z).part σ t y).QueryBound 0)
    (adds : ∀ i z, (R i z).Asks d e) (le : e ≤ d) (change) (i) : let u := markedKit make s R back part same mark change i
    (∀ ν, (outset (I := I.also Z) (eachMarked R back part same mark) (i := i) (firstThen make s a i ν)).QueryBound (b + c + d)) ∧ ∀ σ, (∀ m l, (u.batch σ m l).QueryBound (b + c + d)) ∧ ∀ t y, (u.part σ t y).QueryBound 0 :=
  ⟨fun ν => ManyProofsKit.qb_bind (ManyProofsKit.qb_bind (m i) fun z => qb_done ((k i z).1 ν) _) fun _ => qb_done ((Asks.behind (adds i)).1 ..) _,
    fun _ => ⟨fun _ _ => ManyProofsKit.qb_mono (show c + e ≤ _ by omega) (ManyProofsKit.qb_bind (qb_done (((k i _).2 _).1 ..) _) fun _ => qb_done ((adds i _).2 ..) _), fun _ _ => qb_done (qb_done (((k i _).2 _).2 ..) _) _⟩⟩
end Recast
end VerifiableInference
namespace FlashProve.Compiler.Star
open VerifiableInference Counted
open RandomizedOracleAlgorithm (each)
variable (S : Star ℕ) (z : S.Secrets) {masters : ℕ} {Master : Type} (master : Fin masters → RandomizedOracleAlgorithm Master) (masterOf : Fin S.n → Bool → Fin masters) {I : Interface} {M : Fin S.n → Type}
  (kit : ∀ i, Service (I.moded (M i))) (outset : ∀ i, (Bool → Master) → RandomizedOracleAlgorithm (Commitment × I.Published × (kit i).State)) (drawn : ∀ i, (kit i).State → (S.node i).T.Randomness)
  (sides : ∀ i, (kit i).State → DeterministicOracleAlgorithm Seen) (route : (Σ i, M i) → List ClientRequest → Σ i, M i)
/-- As files and spokesOn, where each kit tells the sides of its first copies. -/
def filesBy (r : ∀ i, (S.node i).T.Randomness) (seen : Fin S.n → DeterministicOracleAlgorithm Seen) : RandomizedOracleAlgorithm S.Files :=
  (each fun i => (seen i).asExperimentStep).bind fun sides => (each fun j => (S.stock j).make (z.y j)).bind fun roots =>
  (each fun e => let B := S.bond e; let a := sides (S.nodeOf e); let b := roots (S.stockOf e)
    B.own.bind fun o => (B.make (z.data e (r _) b.1) o a.1 (B.order b.2.2 a.2)).asExperimentStep).bind fun made => .done (fun j => (roots j).2.1, made)
def spokesBy : Spokes I M :=
  { S.spokesOn z master masterOf kit outset drawn route with
    tie e state root := let B := S.bond e; (sides _ state).asExperimentStep.bind fun a => B.own.bind fun o => (B.make (z.data e (drawn _ state) root.1) o a.1 (B.order root.2.2 a.2)).asExperimentStep }
theorem spokesBy_fill (h) : let P := S.spokesBy z master masterOf kit outset drawn sides route; ∀ state : ∀ i, (P.kit i).State, (S.filesBy z (fun i => drawn i (state i)) fun i => sides i (state i)).run h = P.files h (fun _ => none, fun _ => none) state := fun state => by
  rw [filesBy, Ride.run_bind, each_sure, PMF.pure_bind, Ride.run_bind]
  refine Spokes.under fun b => (Ride.run_map ..).trans (Eq.symm ((congrArg (PMF.map _) (each_map (fun _ => id) fun e => ?_)).trans (PMF.map_comp ..)))
  exact (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (Ride.run_step ..)).trans ((PMF.pure_bind ..).trans (PMF.map_id _).symm))
end FlashProve.Compiler.Star
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
/-- A kit's first files with its tags and seals, or a twin with its root. -/
abbrev FilesOnce : Type := Commitment × List ProofFiles × (Bool → Tag × Bytes) ⊕ Star.Posted × List Bytes
variable (J : Ring)
abbrev onceInterfaceBegun : Interface := J.onceInterface.coming (Fin J.n ⊕ Fin J.ties.k) FilesOnce
abbrev PartsAt : Type 1 := ∀ i, (Bool → Bytes) → J.TaggedParts i
variable {J} (x : J.circle.Secrets)
def onceShows (published : J.onceInterface.Published) (_ : List J.onceInterface.BatchFile) : Fin J.n ⊕ Fin J.ties.k → FilesOnce :=
  Sum.elim (fun i => .inl ((published.1.1 i).1, (published.1.1 i).2, published.2 i)) fun e => .inr (published.1.2.1 (J.ties.rootOf e), published.1.2.2 e)
/-- As OnceServed, for some first files of all kits, roots and twins, among them all that were shown. -/
def OnceServedBegun (hash : Hash) : ServiceView J.onceInterfaceBegun → Prop := Came onceShows (OnceServed x hash)
section
variable (T : J.PartsAt)
abbrev nodeAt (i) (made : Stamps) := (T i fun g => tagsOf (fun _ => made) (i, g)).node (J.site i).budget
abbrev kitAt (i) (made : Stamps) : Service ((Ride.Linked Unit ℕ).moded (Option (J.Tagged i))) := (nodeAt T i made).service (x.own i)
abbrev stampingOwn (i) (made : Stamps) : Recast ((Ride.Linked Unit ℕ).moded (Option (J.Tagged i))) (Option (J.site i).member.Places) (List ProofFiles) (keyedTurns Unit).BatchFile := (stampingAt (fun _ => made) i).withLinks _
abbrev backAt (i) : Option (J.Tagged i) → Option (J.site i).member.Places := Option.map fun z => ((J.site i).rooms.named z).1
abbrev outsetAt (i made) (drawn : Bool → Kits.Master (Slot p128 J.size)) : RandomizedOracleAlgorithm (Commitment × List ProofFiles × (kitAt x T i made).State) := Kits.outset (nodeAt T i made) (x.own i) ((J.site i).provider.troupe.written J.size drawn)
abbrev makeAt (i : Fin J.n) := (J.site i).rooms.outer.make
abbrev onceKit := Recast.markedKit (I := Ride.Linked Unit ℕ) makeAt (kitAt x T) stampingOwn backAt Beside.keyedPart (fun _ _ => rfl) stampsOf (Proof.labels x).tag
abbrev onceOutset (i) (drawn : Bool → Kits.Master (Slot p128 J.size)) := Recast.outset (I := (Ride.Linked Unit ℕ).also Stamps) (Recast.eachMarked (I := Ride.Linked Unit ℕ) stampingOwn backAt Beside.keyedPart (fun _ _ => rfl) stampsOf) (i := i) (Recast.firstThen makeAt (kitAt x T) (outsetAt x T) i drawn)
def onceSpokes (held : ∀ e, (J.circle.tie e).bound.Hands) := ((Once.wheel J).star (T · fun _ => []) (J.circle.tie · |>.bound.wide) held).spokesBy ((Once.wheel J).hands _ _ _ x.own held) J.drawMaster J.master (onceKit x T) (onceOutset x T)
  (fun _ state => state.2.2.2.2.2.1) (fun i state => (nodeAt T i state.2.2.1).sides (x.own i) state.2.2.2.2.2.1) (Circle.route x)
/-- As keyedBegunOn; a kit first makes the indexes of its one-time programs. -/
def onceBegunOn (held : ∀ e, (J.circle.tie e).bound.Hands) : Service J.onceInterfaceBegun := .coming (onceSpokes x T held).core (onceSpokes x T held).make
end
def onceSimulatorBegun := ((onceSimulator x).coming onceShows).extend (Star.same J.onceInterfaceBegun).remembering
def onceOpeningBegun : Opening (onceSimulatorBegun x) (Option J.circle.interface.Mode) (Option ℕ) := Later.kept (Coming.opening onceShows (onceOpening x))
variable {x}
def Rules.onceUnruledBegun (rules : Rules x) : Service J.onceInterfaceBegun := onceBegunOn x (fun i t => rules.proversAt (t ·.2) i) fun e => ⟨_, rules.hand e⟩
/-- **The service under keys**: nothing is made at the start. -/
def Rules.onceServiceBegun (rules : Rules x) : Service J.onceInterfaceBegun := rules.onceUnruledBegun.underRule endRule
def onceDrawnBegunBy {count} (rules : Fin (count + 1) → Rules x) (keys : Option (KeyPlan J.onceInterfaceBegun.Call)) : Service J.onceInterfaceBegun := Service.underRule endRule <| fromKeys keys <| drawnService fun c => (rules c).onceUnruledBegun
namespace Once
open _root_.KL.Final.Joined Ring.Proof Ring.Keyed
set_option maxHeartbeats 1600000 in
theorem servesBegun [Lifetime] (T : J.PartsAt) (held) : let P (t : J.Tags) i := T i fun g => t (i, g)
    let ahead := onceOver x fun t => taggedBesides x (P t) (filesOf x (P t) fun e => (J.circle.tie e).bound.wide.only (held e))
    (∀ {Q}, HoldsInEveryRun ahead J.circle.limits Q → HoldsInEveryRun (onceBegunOn x T held) J.limitsBegun fun h => Came onceShows (Q h)) ∧ ∀ {A B} {Y : ServiceSimulator J.onceInterface A B} {leak ε},
      ZeroKnowledgeBy Y ahead leak J.circle.limits ε → ZeroKnowledgeBy ((Y.coming onceShows).extend (Star.same _).remembering) (onceBegunOn x T held) (leakBegun leak) J.limitsBegun ε := by
  intro P ahead
  let S := (wheel J).star (T · fun _ => []) (J.circle.tie · |>.bound.wide) held; let z := (wheel J).hands (T · fun _ => []) (J.circle.tie · |>.bound.wide) held x.own held
  let more (y : Fin J.n → Stamps) (σ : ∀ i, (kitAt x T i (y i)).State) := S.filesBy z (fun i => (σ i).2.2.1) fun i => (nodeAt T i (y i)).sides (x.own i) (σ i).2.2.1
  have : Nonempty (onceSpokes x T held).Files := (inferInstance : Nonempty FilesOnce)
  have F h := (Spokes.fills (onceSpokes x T held) (S.spokesBy_fill z J.drawMaster J.master (onceKit x T) (onceOutset x T) _ _ (Circle.route x)) h).reshaped Recast.marksApart (see' := onceShows) fun _ => funext₂ fun _ i => by cases i <;> rfl
  have e := Recast.behind_also (I := Ride.Linked Unit ℕ) makeAt (kitAt x T) stampingOwn backAt Beside.keyedPart (fun _ _ => rfl) (fun i made drawn => outsetAt x T i made (drawn ∘ J.master i)) stampsOf J.draw (Circle.route x) (labels x).tag more (same' := back)
  exact ⟨fun q => Coming.holds F (Service.Same.holds e (cast (by computes) q)), fun q => Coming.hides F (Service.Same.hides e (cast (by computes) q))⟩
def strapped (T : J.PartsAt) (E : ∀ e, Ridden p128 Unit (J.circle.wheel.Drawn (J.ties.memberOf e))) : Service J.onceInterfaceBegun :=
  let S : Compiler.Star ℕ := ⟨J.n, J.ties.m, J.ties.k, fun i => (T i fun _ => []).node (J.site i).budget, fun j => (E (J.ties.maker j)).stock (), fun e => (E e).bond ((), fun _ _ => 0, fun _ _ => 0), J.ties.memberOf, J.ties.rootOf⟩
  let P := S.spokesBy ⟨x.own, fun _ => (), fun e r d => ((), r.1, Tied.retape (J.ties.tie e).cut d)⟩ J.drawMaster J.master (onceKit x T) (onceOutset x T) (fun _ state => state.2.2.2.2.2.1) (fun i state => (nodeAt T i state.2.2.1).sides (x.own i) state.2.2.2.2.2.1) (Circle.route x)
  .coming P.core P.make
set_option maxHeartbeats 800000 in
theorem strapped_eq (T held) : onceBegunOn x T held = strapped (x := x) (fun i t => pinned (T i t) (x.own i)) fun e => (J.circle.tie e).bound.wide.only (held e) := by computes
set_option maxHeartbeats 1600000 in
theorem adoptedBegun (rules : Rules x) : let K := J.taking (adopting rules); let y : K.circle.Secrets := x.taking _; ∃ hands : Hands y, rules.onceUnruledBegun = onceBegunOn y (fun i t => proversAt (J := K) (t ·.2) i) hands.held := by
  let T := adopting rules
  have index j s : (rules.routine j).tables.index s (x.own j) = (T j).1.1.index s (x.own j) := Eq.symm (adopt_index ..)
  let held e : (J.circle.tie e).bound.Hand ((T (J.ties.memberOf e)).1.1, x.own _) := { rules.hand e with index g s z u := ((rules.hand e).index g s z u).trans (index ..) }
  refine ⟨⟨held, rules.rows⟩, Eq.trans (b := onceBegunOn x (fun i t => proversAt (J := J.taking T) (t ·.2) i) fun e => ⟨_, held e⟩) ?_ (by computes)⟩
  rw [Rules.onceUnruledBegun, strapped_eq, strapped_eq]
  exact congrArg₂ strapped (funext₂ fun i t => congrFun (adopted (t ·.2) rules) i) (funext fun e => Bound.only_eq ..)
variable (formed : J.FormedOnce)
include formed
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem asksBegun (hands : Hands x) (renews : J.circle.Renews) : (onceBegunOn x (fun i t => proversAt (t ·.2) i) hands.held).AsksAtMost 0 (30 * 2 ^ 51) 0 := by
  let C := J.circle; let S := C.wheel.star (provers J) (C.tie · |>.bound.wide) hands.held; let T : J.PartsAt := fun i t => proversAt (t ·.2) i
  have : Nonempty (onceSpokes x T hands.held).Files := (inferInstance : Nonempty FilesOnce)
  have short (s : Setup) (f : s.Formed) (bytes first) : ((s.sealingUnder bytes).make first).asExperimentStep.QueryBound (2 ^ 47 + 2 ^ 42) := by
    have n := (s.kernel.named (s.names bytes)).index.length_pieces; have calls : (s.kernel.named (s.names bytes)).queries + (s.kernel.named (s.names bytes)).guard.queries + 2 * (s.kernel.named (s.names bytes)).index.counts.sum ≤ 2 ^ 48 := (Final.Proof.checked s.accepted).2.1
    exact FewAlg.queryBound (FewAlg.mono (fun _ => id) (Guarded.Formed.few_indexer (Spun.formedNamed (s.names bytes) f) _ _) (by omega))
  have few i made : (stampingOwn (J := J) i made).Asks (2 ^ 52 + 2 ^ 47 + 2 ^ 49) (5 * 2 ^ 47 + 4) :=
    (Sealing.stamped_asks (Sealing.asks (ManyProofsKit.qb_mono (by have := (J.site i).rooms.few; rw [List.length_finRange]; omega) (Ride.qb_mapM (fun room => short _ ((formed.1 i).1 room).1 _ _) _)) fun made cs mode files links => by
      rw [Sealing.paste, Rooms.Keyed.Proof.rewriteUnder]; exact (Final.Keyed.Proof.cheapUnder ((formed.1 i).1 mode.1).1 _).2 ..) ((Rooms.cheap (formed.1 i)).2 _)).withLinks _
  have each {A : Star.Node ℕ} {V f b z o a} (g : (A.narrow V f).Good b z o a) (y) {N : Type} (w : N → _) : (∀ ν, (Kits.outset A y (w ν)).QueryBound a) ∧ ∀ σ, (∀ m l, ((A.service y).batch σ m l).QueryBound a) ∧ ∀ t x, ((A.service y).part σ t x).QueryBound 0 :=
    ⟨fun _ => Nat.zero_add a ▸ ManyProofsKit.qb_bind g.form.draws.1 fun r => qb_done (Star.Node.start_asks g y _) _, (Star.Node.service_asks g y).2⟩
  have good i (made : Stamps) := nodes (x := x) (fun y => tagsOf (fun _ => made) (i, y.2)) (formed' formed) renews (fun i => Rooms.Proof.idle (J.staff i)) i
  have k i made := let ⟨_, _, ⟨g⟩⟩ := good i made; each (A := nodeAt T i made) g (x.own i) ((J.site i).provider.troupe.written J.size)
  obtain ⟨_, a, b, c⟩ := Spokes.asks (onceSpokes x T hands.held) (a := 2 ^ 42 + (2 ^ 53 + 2 ^ 48) + (2 ^ 52 + 2 ^ 47 + 2 ^ 49)) (fun _ => masterQuiet _)
    (fun i => Recast.marked_few (I := Ride.Linked Unit ℕ) (fun i => (Rooms.cheap (formed.1 i)).1) k few (by norm_num) _ i)
    (S.spokes_parts (z := C.wheel.hands _ _ _ x.own hands.held) (master := J.drawMaster) J.master (fun i => (J.site i).provider.troupe.written J.size) (scores x) (Circle.route x) (fun i => ⟨_, _, _, _, _, nodeGood renews i⟩) fun j => ⟨_, _, ⟨Ridden.stockGood (C.tie (C.maker j)).bound.each _⟩⟩).2
    fun e σ _ => let ⟨_, _, ⟨g⟩⟩ := good (S.nodeOf e) σ.2.2.1; ManyProofsKit.qb_bind (FewAlg.queryBound (g.turn.2 _ _).1.2) fun _ => ManyProofsKit.qb_bind (Star.own_quiet _) fun _ =>
      FewAlg.queryBound (Ridden.few_made (C.tie e).bound.each ((C.tie e).bound.facts.2.2.2.1.trans (Nat.le_add_right ..)) (hands.held e, fun _ _ => 0, fun _ _ => 0) _ _ _ _)
  have all : (onceSpokes x T hands.held).service.AsksAtMost 0 (30 * 2 ^ 51) 0 := ⟨_, a, b, fun σ u => (c σ u).imp_left fun k m l => (k m l).imp_left (QueryBound.mono' _ (by norm_num))⟩
  exact cast (by computes) all
variable {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 800000 in
theorem ruledBegun [Lifetime] (rules : Rules x) (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) :
    (HoldsInEveryRun (I := J.onceInterfaceBegun) rules.onceUnruledBegun J.limitsBegun fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServedBegun x hash view) ∧ rules.onceUnruledBegun.AsksAtMost 0 (30 * 2 ^ 51) 0 ∧
    ZeroKnowledgeBy (I := J.onceInterfaceBegun) (onceSimulatorBegun standIn) rules.onceUnruledBegun (leakBegun (Circle.leak x :)) J.limitsBegun (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) := by
  have k := ruledBy formed (x := x) rules room quiet k'
  have b := servesBegun (x := x) (fun i t => rules.proversAt (t ·.2) i) fun e => ⟨_, rules.hand e⟩
  refine ⟨fun run h v m finds hash e => (b.1 k.1 run h v m).imp fun _ => And.imp_left (· finds hash e), ?_, b.2 (Y := (onceSimulator standIn :)) k.2.2⟩
  obtain ⟨hands, e⟩ := adoptedBegun rules
  rw [e]; exact asksBegun (J := (J.runBy other).taking (adopting rules)) formed hands fun i => (room.renews i).1
omit formed in
theorem price [Lifetime] : KeyPlan.price (2 ^ 64 + 0 + Lifetime.turns * (30 * 2 ^ 51)) Lifetime.turns ≤ Lifetime.square / 2 ^ 195 := by
  simp only [KeyPlan.price, VerifiableInference.sharedError]; over_turns
end Once
variable (standIn : J.circle.Secrets) {other : J.Other} (x : (J.runBy other).circle.Secrets)
/-- As ServesBegun‡, under all keys. -/
def OnceServesBegun [Lifetime] (service : Service J.onceInterfaceBegun) (error : ℝ≥0∞) : Prop :=
  HoldsInEveryRun service J.limitsBegun (OnceServedBegun x :) ∧ ZeroKnowledgeBy (onceSimulatorBegun standIn) service (leakBegun (Circle.leak x :)) J.limitsBegun error ∧
  ZeroKnowledgeLater (onceOpeningBegun standIn).simulator service (onTurns (picked x :)) (onTurns (verdictsIn x :)) (fun batch member => (onTurns (scoreIn x · member :) batch).join) J.limitsBegun (error + 1 / 2 ^ 192)
variable {standIn x}
/-- **4 and 5 under roots and all keys, for kits, roots and twins made at any turn**, with rules of one's own, fixed or drawn, by one simulator. -/
theorem rulesServeOnceBegun [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn) : (∀ rules : Rules x, OnceServesBegun standIn x rules.onceServiceBegun J.error) ∧
    ∀ count (rules : Fin (count + 1) → Rules x) keys, OnceServesBegun standIn x (onceDrawnBegunBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have k rules := Once.ruledBegun formed (x := x) rules room quiet stands
  have later {s e} (u : ZeroKnowledgeBy (onceSimulatorBegun standIn) s (leakBegun (Circle.leak x :)) J.limitsBegun e) := And.intro u (Later.later (now := onTurns (picked x :)) (bitCheck := onTurns (verdictsIn x :))
    (own := fun batch member => (onTurns (scoreIn x · member :) batch).join) (Coming.opening_good (see := onceShows) (Once.later formed standIn)).kept u (fun
      | ⟨.inl m, l⟩, a => (Afterwards.toldRing x ⟨m, l⟩ a).imp_right fun e => (congrArg (PMF.map _) e).trans (PMF.pure_map ..)
      | ⟨.inr _, l⟩, a => by cases List.map_eq_nil_iff.1 a; exact ⟨Nat.zero_le _, rfl⟩) ⟨le_rfl, le_rfl⟩)
  exact ⟨fun rules => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (k rules).1 (fun _ _ _ => id) run h view seen h rfl, later fun run => ((k rules).2.2.underRule endRule_rare run).imp_left (·.trans Once.ruled)⟩,
    fun _ rules keys => ⟨keyed_holds (I := J.onceInterfaceBegun) keys (fun _ _ _ => id) fun c => (k (rules c)).1, later (undrawn (keyed_hides (I := J.onceInterfaceBegun) (e := J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) keys (fun c => (k (rules c)).2) Once.ruled
      Once.price))⟩⟩
end KL.Final.Ring
namespace KL.Final.Group
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
/-- **A group under all keys whose kits, masters, roots and twins are made at any turn**, behind the programs' yeses. -/
theorem servesBegunBesideRootsOnce [Lifetime] {G : Group} (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0)) : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → let Common (safeguard : ∀ kit, (G.sets kit).Safeguard) := ∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1
      (∃ safeguard, Common safeguard) ∧ ∀ (weights : (G.sets 0).Weights) safeguard, Common safeguard → ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Ring.Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets),
      let Serves := Ring.OnceServesBegun (J := J.taking tables) standIn (other := ⟨other.provider, other.tables, other.rule⟩) x
      (∀ rules : Ring.Rules x, Serves rules.onceServiceBegun J.error) ∧ ∀ count (rules : Fin (count + 1) → Ring.Rules x) keys, Serves (Ring.onceDrawnBegunBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) := by
  obtain ⟨staff, alike, tie, same, is, room, asked, flat, stands⟩ := yes.ring
  refine ⟨staff, alike, tie, same, is, ?_⟩
  intro J
  refine ⟨fun level apart => ((yes.kept apart).shared (is.1 · |>.1)).imp_right fun k w s common => ?_, fun some => ?_⟩
  · obtain ⟨twins, one⟩ := flat level; obtain ⟨all, e⟩ := one.spread 0 w; obtain ⟨T, shared⟩ := k s common all
    obtain ⟨o, x, a, b⟩ := Ring.servedAt twins asked (staff := T) (x := fun i => (all i, s i)) shared all fun i j => (e i).trans (e j).symm
    exact ⟨o, x, a, fun i => by rw [b]; exact ⟨e i, rfl⟩⟩
  obtain ⟨T, y, quiet, tied⟩ := stands some
  refine ⟨T, y, fun other x => ?_⟩
  have k rules := Ring.rulesServeOnceBegun (J := J.taking T) formed ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩ quiet (tied other x rules) (other := ⟨other.provider, other.tables, other.rule⟩) (x := x)
  exact ⟨fun rules => (k rules).1 rules, fun n rules keys => (k (rules 0)).2 n rules keys⟩
end KL.Final.Group
