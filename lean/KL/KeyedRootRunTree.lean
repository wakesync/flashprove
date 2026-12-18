-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootRunTree.lean: completeness and zero knowledge for the provider of KL/KeyedRootRun, under keys that name tags. After KL/KeyedRootServes, KeyedGRunKitsServes, KeyedOnceRootRing and KeyedInOrderRoot. -/
import KL.KeyedRootRunHides
import KL.KeyedRootByKitWrap
import KL.KeyedGRunKitsTop
import KL.FinalOnceTwoPartyKits
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
namespace Kits.Root
variable {K : Kits}
theorem real_asked {R : K.Root} {X Drawn : Type} {first : DeterministicOracleAlgorithm X} {P : R.Providers X} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset more} (rows safeguards) :
    Mix.Real first.asExperimentStep (((P.behind first).whole budget (drawBehind first draw) (outsetBehind first P.kits budget outset) (moreBehind first P budget draw outset more) rows safeguards).asking () slotPart)
    fun x => ((P.at x).whole budget draw (outset x) (more x) rows safeguards).asking () slotPart := by
  let model := P.weights rows
  have up {x} (σ : ∀ kit, (((P.kits x).service model safeguards kit).within (budget kit)).State) (i a) : Function.update (β := fun kit => (((Kits.Provider.behind first P.kits).service model safeguards kit).within (budget kit)).State)
      (fun kit => ((σ kit).1, ⟨x, (σ kit).2⟩)) i (a.1, ⟨x, a.2⟩) = fun kit => ((Function.update σ i a kit).1, ⟨x, (Function.update σ i a kit).2⟩) := funext fun j => by
    by_cases e : j = i
    · subst e; simp only [Function.update_self]
    · simp only [Function.update_of_ne e]
  refine Mix.real_of (fun x σ => (fun kit => ((σ.1 kit).1, ⟨x, (σ.1 kit).2⟩), σ.2)) (start_behind rows safeguards) (fun h x σ m l => ?_) fun h x σ i a => ?_
  · obtain ⟨kit, m⟩ := m
    simp only [Service.asking, Provider.whole, Service.also, Providers.behind, Providers.at, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind, Ride.run_bind]
    split; swap
    · simp only [pure, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.pure_map]; exact congrArg (fun z => PMF.pure (_, _, z, _)) (up σ.1 kit (_, _))
    cases m <;> simp only [bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] <;> exact congrArg _ (funext fun _ => congrArg (fun z => PMF.pure (_, _, z, _)) (up σ.1 kit (_, _)))
  · simp only [Service.asking, Provider.whole, Service.also, Providers.behind, Providers.at, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, Kits.Provider.behind, LinkingService.behind]
    obtain _ | kit := σ.2[i]?; · exact Eq.symm (PMF.pure_map ..)
    simp only [Option.elim_some, Ride.run_bind]
    cases batchAt (σ.1 kit).1 _ <;> simp only [Option.elim, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    · exact congrArg (fun z => PMF.pure (_, z, _)) (up σ.1 kit (_, _))
    · exact congrArg _ (funext fun y => congrArg (fun z => PMF.pure (_, z, _)) (up σ.1 kit ((σ.1 kit).1, y.2)))
theorem real_congr {I : Interface} {X Ask : Type} {first : RandomizedOracleAlgorithm X} {t} {s s' : X → Service I} {ask} {cut : Ask → I.Part → I.Part} (k : Mix.Real first t fun x => (s x).asking ask cut) (e : ∀ x, s x = s' x) :
    Mix.Real first t fun x => (s' x).asking ask cut := funext e ▸ k
namespace ByKit
open CommitAndProve.Preprocessing (Completeness renewing byGroup)
open KL.Keyed.Proof.Serving hiding opening keys committed Kept
open KL.Keyed.Kits.Proof.Serving (Stands forM_passes)
open Keyed.Proof.DealingRooted (linked)
open Root.Proof (verify_model)
variable {T : K.Root} {Key : Type} {key : Key → K.Place × ℕ} {f : Hash}
section
variable {provider : T.Provider} {rows safeguards}
theorem committed {cm π mst cm' π' st} (m : (cm, π, mst) ∈ (((linked provider key).commitModel () rows).run f).support) (m' : (cm', π', st) ∈ (((linked provider key).commitSafeguards () mst safeguards).run f).support) : let model := provider.weights rows
    ∃ r ∈ (provider.kits.sample.run (endRule.on f)).support, ∃ made ∈ ((provider.files rows r).run (endRule.on f)).support,
      let a kit := cut (headLength (K.modes kit).model) ((provider.kits.releaseModel model r kit).evaluate (endRule.on f)); let b kit := cut (headLength (K.part kit)) ((provider.kits.releaseSafeguard model safeguards r kit).evaluate (endRule.on f))
      let root := T.laid made.2 fun kit => (provider.names model r kit).evaluate (endRule.on f)
      cm = (root.1, (a · |>.1)) ∧ π = (root.2, (a · |>.2)) ∧ mst = (made.1, model, r) ∧ cm' = (noRoot, (b · |>.1)) ∧ π' = (noTwins, (b · |>.2)) ∧ st = (fun _ => [], ⟨model, safeguards, r, provider.kits.begin model safeguards r, fun _ => 0, 0⟩) := by
  obtain ⟨out, m', e⟩ := mem_then.1 m'
  obtain ⟨r, hr, made, hm, k⟩ := Root.Proof.committed (key := key) (cm' := out.1) (π' := out.2.1) (st := (none, out.2.2)) m (mem_then.2 ⟨out, m', mem_done.2 rfl⟩)
  obtain ⟨rfl, rfl, rfl⟩ := mem_done.1 e
  exact ⟨r, hr, made, hm, k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, congrArg (Prod.mk _) (congrArg (·.2) k.2.2.2.2.2)⟩
theorem keys {α : Type} {rest : (linked provider key).Keys → CommitAndProve.OracleAlgorithm 256 α} {out} (m : out ∈ (((linked provider key).withKeys rest).run f).support) :
    ∃ a ∈ ((rest (((), ()), fun name => (((((), ()), (key name).1.1), key name), (((), ()), (key name).1.1), key name))).run f).support, out = some a := by
  obtain ⟨a, m, e⟩ := mem_then.1 (show out ∈ (CommitAndProve.OracleAlgorithm.run f (CommitAndProve.OracleAlgorithm.bind (rest _) _)).support from m)
  exact ⟨a, m, mem_done.1 e⟩
theorem opening (opens : Opens provider) (rows safeguards) : CommitAndProve.Pr (CommitAndProve.Preprocessing.openExp (linked provider key) rows safeguards) (fun _ => {some false}) ≤ 0 := by
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (Root.Proof.opening (key := key) opens rows safeguards)
  refine congrArg (CommitAndProve.OracleAlgorithm.bind · _) (congrArg ((argument provider key).commitModel () rows).bind (funext fun a => ?_))
  exact (CommitAndProve.Preprocessing.Proof.bind_assoc ..).trans (.symm ((CommitAndProve.Preprocessing.Proof.bind_assoc ((argument provider key).commitSafeguards () a.2.2 safeguards) ..).trans rfl))
theorem verify_below (vk) (model safeguard : Told K) : ∀ request proof, (linked provider key).verify vk model safeguard request proof = (Kits.Proof.ServingByKit.linked provider.kits key).verify vk model.2 safeguard.2 request proof
  | none, .inl _ | none, .inr _ | some _, .inl _ | some _, .inr (none, _) | some _, .inr (some _, _) => rfl
theorem prove_below (pk st) : ∀ request, (linked provider key).prove pk st request = (Kits.Proof.ServingByKit.linked provider.kits key).prove pk st request
  | none | some _ => rfl
end
theorem serves {X Drawn : Type} {n : ℕ} {D : T.Several X n} {x : X} {seating : Seating K.Place} {company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
    {outset : ∀ i model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((D.kits i x).service model safeguards kit).within (budget kit)).State)}
    {more : ∀ i rows safeguards, ((D.kits i x).whole budget draw (outset i) (D.weights rows) safeguards).State → RandomizedOracleAlgorithm T.Files}
    {R : CommitAndProve.Preprocessing.Relation Key T.Rows K.Safeguards Request Unit} {links N : K.Kit → ℕ} {turns : ℕ} {admits : Fin (n + 1) → T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
    (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (starts : ∀ i, Starts ((D.one i).at x) budget draw (outset i) (more i)) (begins : ∀ i, Begins ((D.one i).at x) budget draw (outset i)) (twins : ∀ i, TwinsPass ((D.one i).at x) budget draw (outset i) (more i))
    (opens : ∀ i, Opens ((D.one i).at x)) (ordered : ∀ i, Kits.InOrder (D.kits i x)) (few : turns < 2 ^ 64) (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches)
    (empty : ∀ i rows safeguards kit, ∃ mode, admits i rows safeguards kit mode [])
    (right : ∀ name rows safeguards request, R.holds name rows safeguards request → R.takes name request → let kit := (key name).1.1; let mode := (key name).1.2; let prompt := (key name).2 :: request.words; let a := alone (key name).2 request; let model := D.weights rows
      (∀ i, ∀ d ≤ seating.bound ⟨kit, mode⟩ a, admits i rows safeguards kit mode (company model safeguards ⟨kit, mode⟩ a d) ∧ (company model safeguards ⟨kit, mode⟩ a d)[seating.slot ⟨kit, mode⟩ a d]? = some a) ∧
      Valid kit mode (K.weights model kit) prompt request.reply ∧ K.Fits kit mode prompt request.reply ∧ ∀ bits ∈ request.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt request.reply b → b = bits)
    (serves : ∀ i rows safeguards kit, let model := D.weights rows
      HoldsInEveryRun ((((D.kits i x).service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits i rows safeguards kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash)) :
    Completeness R.withLinks (linked ((D.dealing seating company).at x) key) (byGroup (fun name => (key name).1.1) turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  refine ⟨opening (fun w s r h => opens r.1 w s r.2 h), fun rows safeguards V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  let model := D.weights rows
  obtain ⟨w', m, e⟩ := keys m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨⟨i, r⟩, hr, made, hm, e₁⟩ := committed m₁ m₂
  replace hr : r ∈ ((D.kits i x).sample.run (endRule.on f)).support := by
    obtain ⟨j, k⟩ := AsRun.Proof.mem_sample (f := fun i => (D.kits i x).sample.bind fun drawn => .done (⟨i, drawn⟩ : Σ i, (D.kits i x).Randomness)) hr
    obtain ⟨r', k, e⟩ := mem_bind.1 k
    cases mem_pure.1 e; exact k
  obtain ⟨z, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts i rows safeguards (endRule.on f)).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, (PMF.mem_support_map_iff ..).2 ⟨made, hm, rfl⟩⟩ :)
  have passes := twins i rows safeguards f z started
  obtain ⟨_, begun, u⟩ := Ride.mem_bind started
  obtain ⟨files, -, rfl⟩ := Ride.mem_map_run u
  obtain ⟨ν, d, u⟩ := Ride.mem_bind begun
  obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  have b := begins i rows safeguards _ ν d y (Star.mem_each u')
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₇, rfl, e₅, e₆⟩ := e₃
  replace e₆ := (Prod.mk.inj e₆).1
  replace e₁ : let a kit := cut (headLength (K.modes kit).model) (((D.kits i x).releaseModel (D.weights rows) r kit).evaluate (endRule.on f)); let b kit := cut (headLength (K.part kit)) (((D.kits i x).releaseSafeguard (D.weights rows) safeguards r kit).evaluate (endRule.on f))
      let root := T.laid made.2 fun kit => (D.names i x (D.weights rows) r kit).evaluate (endRule.on f)
      cm = (root.1, (a · |>.1)) ∧ π = (root.2, (a · |>.2)) ∧ cm' = (noRoot, (b · |>.1)) ∧ π' = (noTwins, (b · |>.2)) ∧ st = (fun _ => [], ⟨model, safeguards, ⟨i, r⟩, fun kit => (⟨i, (D.kits i x).begin model safeguards r kit⟩, 0), fun _ => 0, 0⟩) := ⟨e₁.1, e₁.2.1, e₁.2.2.2⟩
  dsimp only [Several.one, Providers.at] at e₄ e₅ e₇
  simp only [← congrFun e₄, ← congrFun e₅, ← congrFun e₇] at e₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e₁
  have begun kit : Stands ((D.kits i x).service model safeguards kit) (budget kit) f (admits i rows safeguards kit) turns (y kit).1 (y kit).2.1 none [] ((D.kits i x).begin model safeguards r kit) := by
    obtain ⟨z, hz, e⟩ := mem_bind.1 (b kit).1
    have e := mem_pure.1 e
    have e' := congrFun e₆ kit
    rw [e] at e' ⊢
    exact .start ((Prod.mk.inj e').2 ▸ hz)
  have once kit := ((begun kit).probe (has kit) (serves i rows safeguards kit) few (Nat.zero_le _) (within kit).2.2 (empty i rows safeguards kit).choose_spec).1
  obtain ⟨ivk, _, _, _, _, -, -, all⟩ := loop (A := linked ((D.dealing seating company).at x) key) (Z := Z) (f := f) (start := _)
    (Kits.Proof.Dealing.Kept (D.kits · x) seating company key model safeguards f budget turns (admits i rows safeguards) i ⟨i, r⟩ (y · |>.1) (y · |>.2.1))
    (fun v st u out _ inv asked made => Kits.Proof.Dealing.Kept.step (p := (D.kits · x)) (model := model) has (serves i rows safeguards) few within (ordered i) (empty i rows safeguards) inv
      (fun request e => (right _ _ _ _ ((fair v u asked).1 request e) ((fair v u asked).2.1 request e)).imp_left (· i)) (fair v u asked).2.2 (by rw [prove_below] at made; exact made))
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨fun _ => [], fun _ => [], _, fun kit => ⟨⟨_, 0, rfl, begun kit⟩, ⟨nofun, le_rfl⟩, ⟨rfl, rfl⟩, le_rfl⟩, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  refine ⟨⟨Keyed.Proof.Serving.passes (verify_model (forM_passes (fun kit => (once kit).1) _) fun kit => ?_), Keyed.Proof.Serving.passes (run_decides ?_)⟩, fun u hu => (congrArg (CommitAndProve.Preprocessing.Passes f) (verify_below ..)).mpr (all u hu)⟩
  · have := passes kit
    simp only [given, laid, cut, List.take_append_drop]; exact this
  · rw [checkSafeguards, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2)]; exact forM_passes (fun kit => (once kit).2) _
end ByKit
end Kits.Root
namespace Ring
open KL.Klv KL.Final FlashProve.Compiler.Ahead
theorem perAsk_unshown {I : Interface} [Inhabited I.Package] {ι Y A B : Type} {p} [Big p] (N : Indexes p ι) (pack : _ → Y) (S : _ → ServiceSimulator I A B) : (N.simulator pack fun t => (S t).perAsk).unshown = (unshown (N.simulator pack S)).perAsk := rfl
variable {J : Final.Ring} [Lifetime]
variable (J) in
/-- onceError, ahead of the rule. -/
def slotError : ℝ≥0∞ := J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + (Lifetime.turns * 2 ^ 50 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 143
section
open Final.Ring
variable (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include formed room quiet stands
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem slotsAt (k : Final.Ring.Tied x) (hands : Final.Ring.Proof.Hands x) (t : J.Tags) {q} (le : q + Lifetime.turns * 2 ^ 24 ≤ Lifetime.turns * 2 ^ 50) : let K := J.runBy other
    ZeroKnowledgeBy (I := J.taggedFace.asking (Option ℕ)) (ServiceSimulator.perAsk (I := J.taggedFace.asking (Option ℕ)) (Compiler.Joint.slotsSimulator ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn)))
      ((taggedBesides x (proversAt (J := K) t) (filesOf x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e))).asking () slotPart)
      (slotLeak (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i)))) { Final.Ring.Keyed.tags (J := K) x q with parts := Lifetime.turns }
      (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + (Lifetime.turns * 2 ^ 50 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  intro K
  let T := Final.Ring.Once.sites (J := K) t x standIn.own
  have near := Final.Ring.Once.across t (Final.Ring.Once.formed' formed) hands room quiet stands k q (by omega)
  rw [if_pos (by omega)] at near
  have still := TwoParty.Once.besidesStill x (proversAt (J := K) t) (filesOf x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e))
  have zk := Compiler.Joint.remembers (node := T.node) near
  rw [← Final.Ring.Once.besides_eq (J := K) t (Final.Ring.Once.formed' (J := K) formed)] at zk
  have z := OwnSlot.askedJoint _ (onceSlots t standIn.own) (by norm_num) _ _ (parts := Lifetime.turns) still (TwoParty.Proof.pairedAll fun _ => .withLinks _) (TwoParty.Proof.fewerParts (show Lifetime.turns + Lifetime.turns ≤ 2 ^ 64 by have := Lifetime.most; omega) zk)
  have z := z.mono' (add_le_add le_rfl (mul_le_mul_left (Nat.cast_le.2 le) _))
  exact cast (by computes) z
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem slotsTied (k : Final.Ring.Tied x) (hands : Final.Ring.Proof.Hands x) : let K := J.runBy other
    let s t := taggedBesides x (proversAt (J := K) t) (filesOf x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e))
    ∀ {t : Service (J.taggedFace.asking (Option ℕ))}, Mix.Real (I := J.taggedFace.asking (Option ℕ)) J.making.asExperimentStep t (fun made => (s (tagsOf (J := K) made)).asking () slotPart) →
    ZeroKnowledgeBy (I := J.taggedFace.asking (Option ℕ)) (slotsInner standIn).perAsk t
      (slotLeak (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i)))) { Final.Ring.Keyed.tags (J := K) x onceMost with parts := Lifetime.turns } (slotError J) := by
  intro K s t real
  have f := Final.Ring.Once.formed' (J := K) formed; have n := room.roots.few.1; have := Lifetime.most; have := Lifetime.least
  have files t := Final.Ring.Once.filesMeek (J := K) t f hands (Final.Ring.Proof.roomBy (other := other) room)
  have meek t := Final.Ring.Once.meek (J := K) t (x := x) f (fun i => (room.renews i).1) n (files t).1 (files t).2
  have seam := Indexes.hides (I := J.taggedFace.asking (Option ℕ)) (Final.Ring.Once.good formed) ((List.length_product ..).trans_le (by rw [List.length_finRange]; show J.n * 2 ≤ _; omega)) Final.Ring.Once.makes
    (T := fun t => (s t).asking () slotPart) (t := fun made => (s (tagsOf (J := K) made)).asking () slotPart) (fun _ => rfl) (fun t h ok u => ⟨((meek t).1 h ok u).1, fun σ => ⟨(((meek t).1 h ok u).2 σ).1, fun _ _ => ((((meek t).1 h ok u).2 σ).2 ..).map _⟩⟩) (s := 2 ^ 61) (b := 2 ^ 55)
    (fun t => ⟨(meek t).2.2.1, fun σ => ⟨((meek t).2.2.2 σ).1, fun i y => ManyProofsKit.qb_bind (n := 0) (((meek t).2.2.2 σ).2 i ()) fun _ => trivial⟩⟩)
    (limits := { Final.Ring.Keyed.tags (J := K) x onceMost with parts := Lifetime.turns }) (by show 2 ^ 61 + (Lifetime.turns * _ + Lifetime.turns * 2 ^ 55) ≤ _; omega) (sim := fun t => (ServiceSimulator.perAsk (I := J.taggedFace.asking (Option ℕ)) (Compiler.Joint.slotsSimulator ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn))))
    fun t => OwnSlot.fewerRuns (slotsAt formed room quiet stands k hands t (q := onceMost + 2 ^ 48) (by unfold onceMost; omega) :) (fun _ _ => id) le_rfl le_rfl le_rfl
  exact Eq.mp (congrArg (ZeroKnowledgeBy · t _ _ _) (perAsk_unshown ..)) (Mix.unshown real seam)
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeBy in
/-- **Hidden**, for any service that first makes the indexes and then serves by these rules under their tags. -/
theorem slotsHide (rules : Final.Ring.Rules x) {t : Service (J.taggedFace.asking (Option ℕ))}
    (real : Mix.Real (I := J.taggedFace.asking (Option ℕ)) J.making.asExperimentStep t fun made => let u := tagsOf (J := J.runBy other) made; (taggedBesides (J := J.runBy other) x (rules.proversAt (J := J.runBy other) u) (rules.filesAt (J := J.runBy other) u)).asking () slotPart) :
    let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    ZeroKnowledgeBy (I := J.taggedFace.asking (Option ℕ)) (slotsInner standIn).perAsk t
      (slotLeak (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i))))
      (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns onceMost Lifetime.turns) (slotError J) := by
  intro C
  obtain ⟨k, hands, e⟩ := Final.Ring.Once.filed rules
  let o : J.Other := { other with tables := Final.Ring.Proof.adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  simp only [(e _ _).1, fun t => (e t (rules.filesAt t)).2] at real
  have z := slotsTied formed room quiet stands (other := o) (x := y) k hands (t := t) (cast (by computes) real)
  exact cast (by computes) z
end
end Ring
namespace Tree
open KL.Klv KL.Final Counted CommitAndProve.Preprocessing
open Keyed.Proof.DealingRooted (linked)
variable {T : Tree} {Key : Type} {seating : Seating (Beside.kits T.beside).Place} (run : T.Run seating)
/-- All right requests that it deals, at the weights that it pairs with the rows. -/
def Run.fitting (key : Key → (Beside.kits T.beside).Place × ℕ) : Relation Key T.Model (Beside.Safeguards T.beside) Request Unit := ⟨fun name rows => (run.kits.fitting key).holds name (run.weights rows), fun _ _ => True, fun _ _ _ _ => ()⟩
variable [Lifetime] (formed : T.ring.FormedOnce) {links N : Fin (T.last + 1) → ℕ} {turns : ℕ} (within : ∀ kit, links kit ≤ (T.site kit).budget.links ∧ N kit ≤ (T.site kit).budget.batches) (few : turns ≤ Lifetime.turns)
  (key : Key → (Beside.tagged T.beside).Place × ℕ)
include formed within few
set_option maxHeartbeats 1600000 in
theorem Run.servesHeld (made : T.ring.Made) (some : ∀ kit, 1 ≤ N kit) : Completeness (run.fitting fun name => (Beside.untagged T.beside (key name).1, (key name).2)).withLinks
    (linked (Kits.Root.heldBy (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce run.providers made) key) (byGroup (fun name => (key name).1.1) turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  let J := T.beside; let w := run.weights; let Y := Beside.outers J
  have F : T.ring.Formed := fun kit => (formed.1 kit).1
  let own i rows s kit := Final.Rooms.Proof.adopting ((run.kits.rules i).routines (w rows) s kit)
  have fits i rows s kit (m : J.Tagged kit) l (total : ¬(J.site kit).provider.first m.1) (takes : ((J.sets kit).setup m.1).Admitted m.2.1 l) : (own i rows s kit).tagged.Fits ((w rows).1 kit, s.1 kit) m l :=
    (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own i rows s kit) ⟨m.1, m.2.1⟩ _ _ (absurd · total) takes)
  have opens i := opensAt (run.rule i) made
  have same {N A} [DecidableEq N] (D) (p : Committed N A) s w r : p.commit s w r = (Paths.Direct.part D p).commit s w r := (Once.Proof.commit_eq (p := p) (D := D) rfl .rfl).symm
  let D : (Kits.Root.held (Y := Y) T.rooted T.under.twinOnce made).Several Unit run.kits.count := ⟨fun i _ => Y.heldBy made ((run.rule i).kitsAt made), w, fun i _ => (run.rule i).namesAt made, fun i _ => (run.rule i).providers.files made⟩
  refine Kits.Root.ByKit.serves (K := Y.held made) (T := Kits.Root.held (Y := Y) T.rooted T.under.twinOnce made) (D := D) (x := ()) (seating := seating.on (Beside.untagged J)) (company := fun w s m => run.kits.dealer.batch w s (Beside.untagged J m))
    (budget := (T.site · |>.budget)) (draw := T.ring.draw) (outset := fun i => (run.rule i).outsetAt made) (more := fun i => (run.rule i).moreAt made)
    (admits := fun i rows s kit => (own i rows s kit).tagged.Fits ((w rows).1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (fun i => startsAt (run.rule i) made) (fun i => At.begins (run.rule i) made F) (fun i rows s h z a kit => ?_)
    (fun i rows s r h => ⟨(opens i rows s r h).1, fun j => ((opens i rows s r h).2 j).trans (congrArg _ (same ..))⟩) (fun i w s kit => Beside.namedInOrder (run.kits.rules i) kit _ w s)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun i rows s kit => ?_) (fun name rows s request right _ => ?_)
    fun i rows s kit => Beside.onceServes (run.kits.rules i) kit (made kit) (formed.1 kit) _ s _ _
  · have k := (congrArg (fun S : Service T.ring.taggedFace => S.Begins (endRule.on h) fun _ y => Final.Ring.Once.Held (Final.Ring.tagsOf made) (endRule.on h) y) ((run.rule i).wholeAt_isRing made rows s)).mpr
      (Ring.At.held (J := T.ring) _ F ((run.rule i).rules rows s) h) z a
    refine (evaluate_underRule ..).trans ((through_evaluate_bind ..).trans ?_)
    split; swap; · rfl
    rename_i e
    exact At.compared made formed ((run.rule i).secrets rows s) (fun j => congrFun (e.symm.trans Kits.Outers.Proof.make_eq) j) k kit
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, fits i rows s kit _ _ (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1 (OneSetup.Proof.idle _)⟩
  · exact ⟨fun i d le => (right.2 _ (.head _) d le).imp_left fun y => (Final.Keyed.Proof.fits (F _) ..).2 ((congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr (y i)), right.1.1, right.1.1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1.1).unique is (right.1.2 bits e)⟩
variable (room : T.ring.HasRoom) {standIn : T.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn)
include room quiet stands
omit within few in
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem slotsHideAt (rule : T.Rule) (w s) : let first := (Beside.outers T.beside).make; let budget kit := (T.site kit).budget; let staff kit := Beside.Proof.staff rule.kits (rule.weights w) s kit
    ZeroKnowledgeBy (I := T.rooted.slotFace) (Ring.slotsInner standIn).perAsk (((rule.providers.behind first).whole budget (Kits.drawBehind first T.ring.draw) (Kits.outsetBehind first rule.providers.kits budget rule.outsetAt)
      (Kits.Root.moreBehind first rule.providers budget T.ring.draw rule.outsetAt rule.moreAt) w s).asking () slotPart) (slotLeak (leakOfAll fun kit => leakWithLinks ((staff kit).tagged.best.tells ((rule.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) ((staff kit).tagged.Fits ((rule.weights w).1 kit, s.1 kit) · requests)) Lifetime.turns Ring.onceMost Lifetime.turns) (Ring.slotError T.ring) := by
  intro first budget staff
  let whole : Service (T.ring.taggedFace.asking (Option ℕ)) := ((rule.providers.behind first).whole budget (Kits.drawBehind first T.ring.draw) (Kits.outsetBehind first rule.providers.kits budget rule.outsetAt)
    (Kits.Root.moreBehind first rule.providers budget T.ring.draw rule.outsetAt rule.moreAt) w s).asking () slotPart
  have real := Kits.Root.real_asked (first := first) (P := rule.providers) (budget := budget) (draw := T.ring.draw) (outset := rule.outsetAt) (more := rule.moreAt) w s
  replace real := Kits.Root.real_congr real fun made => rule.wholeAt_isRing made w s
  have k := Ring.slotsHide (J := T.ring) formed room quiet stands (other := ⟨fun i => ⟨(T.site i).provider, rfl, rfl⟩, T.tables, fun e => ⟨_, (T.ties.tie e).equal⟩⟩) (x := rule.secrets w s) (rule.rules w s) (t := whole) (cast (by computes) real)
  exact cast (by computes) k
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy in
theorem Run.hidesTagged : let P := run.providers.behind (Beside.outers T.beside).make; let kitOf name := (key name).1.1
    ZeroKnowledge (run.fitting fun name => (Beside.untagged T.beside (key name).1, (key name).2)).withLinks (linked P key) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns)
      ((Kits.Root.seatedByKit P key (Ring.slotsInner standIn) (seating.on (Beside.untagged T.beside)) Lifetime.turns).linked kitOf) fun queries => if queries ≤ Ring.onceMost then Ring.onceError T.ring else 1 := by
  let staff i w s kit := Beside.Proof.staff (run.kits.rules i) (run.weights w) s kit
  have f := Final.Ring.Once.formed' formed
  have fits {i w s kit m l} (k : ((run.kits.rules i).routines (run.weights w) s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l) : (staff i w s kit).troupe.Fits ((run.weights w).1 kit, s.1 kit) m l := (congrFun₂ (InOrder.Rooms.Proof.adopts _) ..).mpr k
  have each w s : ZeroKnowledgeBy (I := T.rooted.slotFace) (Ring.slotsInner standIn).perAsk (Kits.Root.slotService run.several (Beside.outers T.beside).make (T.site · |>.budget) T.ring.draw (fun i => (run.rule i).outsetAt) (fun i => (run.rule i).moreAt) w s)
      (slotLeak (leakOfAll fun kit => leakWithLinks ((staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))))
      (Limits.all (fun kit move requests => move.elim (requests = []) fun m => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m requests) Lifetime.turns Ring.onceMost Lifetime.turns) (Ring.slotError T.ring) :=
    undrawn (drawn_hides fun i => OwnSlot.fewerRuns (slotsHideAt formed room quiet stands (run.rule i) w s :) (fun | ⟨_, .none⟩, _, k => k | ⟨_, .some _⟩, _, k => k i) le_rfl le_rfl le_rfl)
  exact Keyed.Proof.DealingRooted.zeroKnowledge (K := Beside.tagged T.beside) (T := T.rooted) (D := run.several) (outset := fun i => (run.rule i).outsetAt) (more := fun i => (run.rule i).moreAt)
    (admits := fun w s kit m l => ∀ i, (staff i w s kit).tagged.Fits ((run.weights w).1 kit, s.1 kit) m l) (tells := fun w s kit => (staff 0 w s kit).tagged.best.tells ((run.weights w).1 kit, s.1 kit))
    (fun i => startsAt (run.rule i)) within ⟨few, le_rfl⟩ (fun w s name request v _ r le => let k := v.2 _ (.head _) r le
      ⟨fun i => (Final.Keyed.Proof.fits (f _) ..).2 (fits (k.1 i)), AsRun.Rooms.Proof.told (staff 0 w s _) (Beside.untagged T.beside (key name).1).2 (key name).1.2.2.2 (fits (k.1 0)) v.1.1 v.1.2 k.2⟩) fun w s => (each w s).underRule endRule_rare
end Tree
end KL.Keyed
