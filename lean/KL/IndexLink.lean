-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexLink.lean: links renew both copies, index and all: their provers, zero knowledge and completeness. -/
import KL.IndexZk
import KL.GuardLinkWork
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat Classical
namespace Spun
open _root_.KL.Guarded (sides planSides tries both renewBoth_uniform)
variable {p : ℕ} [Big p] (S : Spun p) (H : PairPlans) (W : S.Witnesses) (L : PairLinks) (first : S.Mode) (trees number : ℕ) {ε : ℝ≥0∞}
abbrev atLink : Spun p := Guarded.atLink S
def Witnesses.atLink : S.atLink.Witnesses :=
  ⟨⟨W.model.branch, W.model.once, nofun, nofun, W.model.blank, nofun, nofun⟩, fun s => ⟨(W.safe s).branch, (W.safe s).once, nofun, nofun, (W.safe s).blank, nofun, nofun⟩, W.index, W.carries, W.blank, W.batch, W.admits, W.verdict⟩
/-- **The provers of the links**: copies behind fresh tails, and the plans on the fresh tapes with the given words' tails. -/
def linkers (x : S.Secrets) (drawn fresh : S.Both H) : Iop.LinkProver ℕ × Iop.LinkProver ℕ :=
  (⟨fun _ _ => column S.model.rows (S.model.wordOf (S.model.tailOf _ fresh.1 1) x.1.1), fun _ => S.atLink.model.attemptOnce (S.atLink.plansOf (S.after H L) false) (W.atLink S).model false x.1 (renew drawn.1 fresh.1)⟩,
    ⟨fun s _ => column S.safe.rows (S.safe.wordOf (S.safe.tailOf _ fresh.2 1) (W.load s x).2.1),
      fun s => (S.atLink.at s).safe.attemptOnce (S.atLink.plansOf (S.after H L) true) ((W.atLink S).safe s) false (W.load s x).2 (renew drawn.2 fresh.2)⟩)
/-- The compiled honest side, with tables of salts for so many trees. -/
abbrev dressed := (S.customs H W S.bareKinds id id first).honest.laidOut (S.laidAll H S.bareKinds id) (S.even H W S.bareKinds id id first) trees (2 ^ 35)
abbrev dressedTypes : ServiceTypes := { S.honestKinds H S.bareKinds id with Randomness := S.Both H × Salts }
abbrev linkTypes : ServiceTypes := { S.dressedTypes H with Randomness := (S.Both H × Salts) × S.Both H × Salts }
abbrev firstAt (mode : S.Mode) := ((S.strings.at (T := S.honestKinds H S.bareKinds id) mode).dress (S.laidAll H S.bareKinds id mode)).salted
def laterIn (layout layout' : Iop.SchemeLayout ℕ) : LinkStrategies (T := S.dressedTypes H) (S.firstAt H) S.Secrets fun _ => S.Reel H × Salts where
  links mode := (S.strings.at (T := S.honestKinds H S.bareKinds id) mode).links (S.laidAll H S.bareKinds id mode)
  Fresh := S.Both H × Salts
  draw := withSalts (CodeToy.uniform (S.Both H)) trees (2 ^ 35) 32
  provers _ x r _ fresh := let l := S.linkers H W L x r.1 fresh.1
    (l.1.laidOut (S.model.scheme.dress S.model.schemeLayout).copy.2 layout fresh.2, l.2.laidOut (S.indexScheme.dress S.guardLayout).copy.2 layout' (upper fresh.2))
  strategy mode x r fresh := (S.dressed H W first trees).strategy mode x (S.renewBoth H r.1 fresh.1, r.2)
/-- **The links**: fresh tapes and salts, the provers of the links in the layouts, and batches on the new copies. -/
abbrev later := S.laterIn H W L first trees S.model.schemeLayout S.guardLayout
abbrev later' := S.laterIn H W L first trees S.atLink.model.schemeLayout S.atLink.guardLayout
theorem later_eq : S.later H W L first trees = S.later' H W L first trees := by
  have a : S.model.schemeLayout.proof true = S.atLink.model.schemeLayout.proof true := funext fun s => by
    show S.model.layoutOf false _ = S.atLink.model.layoutOf false _
    unfold System.layoutOf; erw [S.side_layout false s]; rfl
  have b : S.guardLayout.proof true = S.atLink.guardLayout.proof true := funext fun s => by
    show S.safe.layoutOf false _ = S.atLink.safe.layoutOf false _
    unfold System.layoutOf; erw [S.side_layout true s]; rfl
  simp only [later, later', laterIn, Iop.LinkProver.laidOut, a, b]; rfl
abbrev asOnce := S.atLink.dressed (S.after H L) (W.atLink S) first trees
abbrev linkedSide := (S.dressed H W first trees).atLink (S.later' H W L first trees) number

theorem both_law : (lawOf (S.linkedSide H W L first trees number).sample).map (S.both H) = lawOf (S.asOnce H W L first trees).sample := by
  change (lawOf (do pure (← withSalts (CodeToy.uniform (S.Both H)) trees (2 ^ 35) 32, ← withSalts (CodeToy.uniform (S.Both H)) trees (2 ^ 35) 32))).map _ =
    lawOf (withSalts (CodeToy.uniform (S.Both H)) trees (2 ^ 35) 32)
  simp only [drawn_bind, drawn_pure, drawn_withSalts, show lawOf (CodeToy.uniform (S.Both H)) = _ from CodeToy.map_uniform _]
  conv_rhs => rw [← renewBoth_uniform, saltLaw, ← mergeBoth_table, ← saltLaw]
  simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, both]
  exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)

/-- What the committers hold, before salts. -/
def naked (string : List Bytes) (x : S.Secrets) (coins : ℕ → SetupCoins) (t : S.Both H) : Held ℕ × Held ℕ :=
  let b := (S.at string).safe.bareHeld _ (W.load string x).2 (coins 1) t.2 (tries (S.atLink.at string).safe (S.atLink.plansOf (S.after H L) true) ((W.atLink S).safe string) (W.load string x).2 (coins 1) t.2)
  (S.model.bareHeld _ x.1 (coins 0) t.1 (tries S.atLink.model (S.atLink.plansOf (S.after H L) false) (W.atLink S).model x.1 (coins 0) t.1), { b with copy := fun c => (guardWord, (b.copy c).2) })
section
variable (mode : S.Mode) (x : S.Secrets) (string : List Bytes) (coins : ℕ → SetupCoins)
theorem held_once (r) : @Eq (List (Held ℕ)) ((S.asOnce H W L first trees).held mode x string coins r)
    [(S.naked H W L string x coins r.1).1.salted r.2, (S.naked H W L string x coins r.1).2.salted (upper r.2)] := rfl
theorem held_linked (r) : @Eq (List (Held ℕ)) ((S.linkedSide H W L first trees number).held mode x string coins r) (let b := S.naked H W L string x coins (S.both H r).1
    [markHeld (b.1.salted (mergeSalts r.1.2 r.2.2)), markHeld (b.2.salted (mergeSalts (upper r.1.2) (upper r.2.2)))]) :=
  congrArg₂ (fun u v => [u, v]) (congrArg (Held.mk _ _ _ _) (funext fun second => by cases second <;> rfl)) (congrArg (Held.mk _ _ _ _) (funext fun second => by cases second <;> rfl))
theorem held_both (r) : @Eq (List (Held ℕ)) ((S.linkedSide H W L first trees number).held mode x string coins r) (((S.asOnce H W L first trees).held mode x string coins (S.both H r)).map markHeld) := by
  rw [held_linked, held_once]
  exact congrArg₂ (fun u v => [markHeld u, markHeld v]) (mergeBoth_low ..).1.symm (mergeBoth_low ..).2.symm
end
abbrev onceAt (mode : S.Mode) := S.atLink.firstAt (S.after H L) mode
abbrev linkPart (mode : S.Mode) : Committed ℕ S.model.Weights × Option (Committed ℕ S.Bare) := let P := (S.later' H W L first trees).after mode; (P.model, P.safeguard)
def side₁ : Honest (T := S.linkTypes H) (upon (T := S.dressedTypes H) (Q := S.firstAt H) (S.linkPart H W L first trees)) S.Secrets (fun _ => S.Reel H × Salts) ℕ :=
  S.linkedSide H W L first trees number
def side₂ : Honest (T := S.linkTypes H) (upon (T := S.dressedTypes H) (Q := S.onceAt H L) (S.linkPart H W L first trees)) S.Secrets (fun _ => S.Reel H × Salts) ℕ :=
  S.side₁ H W L first trees number
set_option maxHeartbeats 1000000 in
theorem linked_eq : S.side₂ H W L first trees number = relink (T := S.dressedTypes H) (S.asOnce H W L first trees) (S.linkPart H W L first trees)
    (S.side₂ H W L first trees number).sample (S.side₂ H W L first trees number).committers (S.both H) :=
  relink_of (T := S.dressedTypes H) (Q := S.onceAt H L) (B := S.asOnce H W L first trees) (S.side₂ H W L first trees number) (S.both H) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) rfl fun m s r t q => by
    have e {x y : (upon (T := S.dressedTypes H) (Q := S.onceAt H L) (S.linkPart H W L first trees) m).Prover} (a : x.copy = y.copy) (b : x.free = y.free) (c : x.seat = y.seat) (d : x.attempts = y.attempts) : x = y := by
      cases x; cases y; simp_all
    exact e (Eq.trans (b := 1) rfl rfl) (Eq.trans (b := littleEndian 32 0) rfl rfl) rfl rfl
theorem held₁ (mode w string coins r) : @Eq (List (Held ℕ)) ((S.side₁ H W L first trees number).held mode w string coins r) ((S.linkedSide H W L first trees number).held mode w string coins r) := rfl
theorem held₂ (mode w string coins r) : @Eq (List (Held ℕ)) ((S.side₂ H W L first trees number).held mode w string coins r) ((S.side₁ H W L first trees number).held mode w string coins r) := rfl
theorem held_relink (mode w string coins r) : (relink (T := S.dressedTypes H) (S.asOnce H W L first trees) (S.linkPart H W L first trees)
    (S.side₂ H W L first trees number).sample (S.side₂ H W L first trees number).committers (S.both H)).held mode w string coins r =
    ((S.asOnce H W L first trees).held mode w string coins (S.both H r)).map markHeld :=
  (congrArg (Honest.held · mode w string coins r) (S.linked_eq H W L first trees number)).symm.trans
    ((S.held₂ H W L first trees number mode w string coins r).trans ((S.held₁ H W L first trees number mode w string coins r).trans (S.held_both H W L first trees number mode w string coins r)))
theorem free_of_salts (w string drawn s s' fresh coins) :
    ((S.linkedSide H W L first trees number).held first w string coins ((drawn, s), fresh)).map (fun held => (held.trim.copy, held.attempts)) =
    ((S.linkedSide H W L first trees number).held first w string coins ((drawn, s'), fresh)).map fun held => (held.trim.copy, held.attempts) := by
  rw [held_linked, held_linked]
  dsimp only [both]
  generalize S.naked H W L string w coins _ = x
  exact congrArg₂ (fun u v => [u, v]) (Prod.ext rfl (funext fun second => by cases second <;> rfl)) (Prod.ext rfl (funext fun second => by cases second <;> rfl))
theorem offline_linked (mode w string coins r) : @Eq (List (Offline ℕ)) ((S.linkedSide H W L first trees number).offline mode w string coins r)
    (((S.asOnce H W L first trees).offline mode w string coins (S.both H r)).map markOffline) := by
  unfold Honest.offline
  rw [held_both, held_once]
  generalize Held.salted _ (S.both H r).2 = x, Held.salted _ (upper _) = y
  rfl
theorem kept_linked (mode w string coins r) (h : (S.linkedSide H W L first trees number).KeptOffline mode w string coins r) : (S.asOnce H W L first trees).KeptOffline mode w string coins (S.both H r) := by
  unfold Honest.KeptOffline at h ⊢
  rw [held_both] at h
  rw [held_once] at h ⊢
  generalize Held.salted _ (S.both H r).2 = x, Held.salted _ (upper _) = y at h ⊢
  exact List.forall_mem_cons.2 ⟨h (markHeld x, 0) (.head _), List.forall_mem_singleton.2 (h (markHeld y, 1) (.tail _ (.head _)))⟩

theorem formLinks (yes : S.passes) (yes' : S.atLink.passes) {sizes} (links) (big : S.forest ≤ trees) (big' : S.atLink.forest ≤ trees) (le : SizesBelow S.atLink.toPair.sizes sizes)
    (form : (S.asOnce H W L first trees).Form W.admits sizes) : (S.dressed H W first trees).FormLinks (S.later' H W L first trees) links W.admits sizes where
  after n _ := by
    refine (show (S.side₁ H W L first trees n).Form W.admits sizes from show (S.side₂ H W L first trees n).Form W.admits sizes from ?_)
    rw [linked_eq]
    refine relink_form (S.both_law H W L first trees n) (S.held_relink H W L first trees n) (fun _ => Eq.trans (b := 1) rfl rfl) form ?_ (fun _ _ _ => rfl) fun w r => ?_
    · have free : (withSalts (CodeToy.uniform (S.Both H)) trees (2 ^ 35) 32).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
      exact noQuery_bind (fun _ => noQuery_bind (fun _ => by trivial) _ free) _ free
    · refine QueryBound.mono' _ le.2.2.2.2.1 (FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (a := S.atLink.toPair.sizes.start) (P := Any)
        (Counted.step (S.few_string yes) (fun string _ => ?_) (Nat.le_add_left _ _)) (fun _ _ => done trivial) le_rfl))
      have runs (R : System p) (P V) (y : R.accepts) (w t point second) := (((R.once_follows P V y w t second point).runs
        (work := (R.layoutOf false (R.offline second).moves).work) (i := 0) (j := 0) (k := 0) (found := true) fun x => by rw [Nat.zero_add]; rfl).answer (names := [dom]) (places := [0])).salted
      exact Counted.step (few_release _ (small_salted (S.model.sizes (sides yes).1).1) (small_salted (S.model.sizes (sides yes).1 true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point => ⟨runs _ _ _ (sides yes').1 _ _ point false _, runs _ _ _ (sides yes').1 _ _ point true _⟩)
        (fun _ _ => Counted.step (few_release _ (small_salted (S.safe.sizes (sides yes).2).1) (small_salted (S.safe.sizes (sides yes).2 true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point =>
          ⟨runs (S.atLink.at string).safe _ _ (sides yes').2 _ _ point false _, runs (S.atLink.at string).safe _ _ (sides yes').2 _ _ point true _⟩)
          (fun _ _ => done trivial) shares.2) shares.1
  saltsBefore w string coins i replace resalts := freshIn_withSalts fun drawn =>
    have within := within_mono (S.cladWithin H W S.bareKinds id id first yes) big
    writes_beside resalts (((S.dressed H W first trees).strategy · w (drawn, default)), ((S.later' H W L first trees).strategy · w (drawn, default)), fun number fresh coins =>
      (((S.dressed H W first trees).afterLink (S.later' H W L first trees) number fresh).held first w string coins (drawn, default)).map fun held : Held ℕ => (held.trim.copy, held.attempts))
      (writes_list within.two resalts (length_held ..) (within.offline w string coins drawn) i) fun s =>
      Prod.ext (congrArg (List.map Held.trim) (held_ofUnsalted _ trees _ first w string coins drawn s)) (Prod.ext rfl (Prod.ext rfl
        (funext fun n => funext fun fresh => funext (S.free_of_salts H W L first trees n w string drawn s default fresh))))
  saltsOfLink n _ w string coins r i replace resalts keeps := freshIn_withSalts fun fresh =>
    have within := (within_mono (S.atLink.cladWithin (S.after H L) (W.atLink S) S.bareKinds id id first yes') big')
    let b := S.naked H W L string w coins (S.renewBoth H r.1 fresh)
    writes_beside resalts ((S.later' H W L first trees).strategy · w r (fresh, default))
      (writes_links (a := markHeld b.1) (b := markHeld b.2) within.two (List.forall_mem_cons.2 ⟨by have := within.offline w string coins (S.renewBoth H r.1 fresh) _ (.head _); exact this,
        List.forall_mem_singleton.2 (by have := within.offline w string coins (S.renewBoth H r.1 fresh) _ (.tail _ (.head _)); exact this)⟩) resalts keeps r.2 i)
      fun s => Prod.ext (congrArg (List.map Held.trim) ((S.held_linked H W L first trees n first w string coins (r, fresh, s)).trans (congrArg₂ (fun u v => [u, v])
        ((show markHeld (b.1.salted _) = (markHeld b.1).salted _ from congrArg (Held.mk _ _ _ _) (funext fun second => by cases second <;> rfl)).trans
          (Held.salted_congr _ fun n lt _ => by interval_cases n <;> simp [mergeBoth, mergeSalts]))
        ((show markHeld (b.2.salted _) = (markHeld b.2).salted _ from congrArg (Held.mk _ _ _ _) (funext fun second => by cases second <;> rfl)).trans
          (Held.salted_congr _ fun n lt _ => by interval_cases n <;> simp [upper, mergeBoth, mergeSalts]))))) rfl

variable {S H W L} (yes : S.passes) (small : 0 < S.slots) (plans : H.passes S.toPair) (links : L.passes S.toPair H) (one : S.Settled) (total : S.Meets H W)
include plans total in
theorem some_rule (g) : 0 < (S.toPair.side g).once.rules.length := by
  cases g
  exacts [(List.length_map _).symm.trans_gt (Nat.zero_lt_of_lt (total.1 W.model.blank).1), (List.length_map _).symm.trans_gt (Nat.zero_lt_of_lt (total.2.1 [] (W.safe []).blank).1)]
include total in
theorem atLink_meets : S.atLink.Meets (S.after H L) (W.atLink S) := by
  have owed (R : Programs) (P : Plans) (K d) (lt : d < R.once.rules.length) : (P.atLink R K).owed R.atLink false d = P.owed R false d := by
    change Props.add ((R.once.rules.map fun _ => {}).getD _ {}) (((List.range _).map _).getD _ {}) = _
    simp [lt, Props.add]
  refine ⟨fun w => ?_, fun s w => ?_, total.2.2⟩
  · have lt := (total.1 w).1.trans_eq (List.length_map _)
    exact ⟨lt.trans_eq ((List.length_map _).symm.trans (List.length_map _).symm), (owed S.toPrograms H.toPlans L.model _ lt).symm ▸ (total.1 w).2.1, nofun⟩
  · have lt := (total.2.1 s w).1.trans_eq (List.length_map _)
    exact ⟨lt.trans_eq ((List.length_map _).symm.trans (List.length_map _).symm), (owed S.guard H.guard L.guard _ lt).symm ▸ (total.2.1 s w).2.1, nofun⟩
include one in
theorem atLink_settled : S.atLink.Settled := fun s => ⟨⟨⟨(one s).1.1.1, (one s).1.1.2⟩, (one s).1.2.1, nofun⟩, ⟨(one s).2.1⟩⟩
include yes plans total in
theorem laidHides (rare : S.Seldom H W S.bareKinds id id first ε) {sizes} (small : 0 < S.slots) (le : SizesBelow S.toPair.sizes sizes) (big : S.forest ≤ trees) :
    (∃ h : (S.dressed H W first trees).Hides (S.tells W) W.admits ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩, h.abort = fun _ => ε) ∧ (S.dressed H W first trees).Form W.admits sizes :=
  Iop.Proof.laidOutHidesAndForm (bounds := ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩)
    (S.hides H W S.bareKinds id id first yes plans total rare)
    (S.noGuess H W S.bareKinds id id first yes plans total _) (S.setApart H W S.bareKinds id id first yes)
    (small_mono (S.cladSmall H W S.bareKinds id id first yes small _) le) (within_mono (S.cladWithin H W S.bareKinds id id first yes) big)

include yes plans links total in
set_option maxHeartbeats 800000 in
theorem hidesLinks {bounds} (e : bounds = ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩) (h : (S.dressed H W first trees).Hides (S.tells W) W.admits bounds)
    (h' : (S.asOnce H W L first trees).Hides (S.tells W) W.admits { bounds with spare := 0 }) (le : h'.abort ≤ h.abort) (count) :
    Nonempty ((S.dressed H W first trees).HidesLinks (S.later' H W L first trees) h count L.opens) := by
  have yes' : S.atLink.passes := Pair.atLink_passes yes (some_rule plans total)
  have total' := atLink_meets (L := L) total
  obtain ⟨plans', each⟩ := of_decide_eq_true links
  have apart := S.setApart H W S.bareKinds id id first yes
  have apart' := S.atLink.setApart (S.after H L) (W.atLink S) S.bareKinds id id first yes'
  have after (n) : ∃ k : (S.linkedSide H W L first trees n).Hides (S.tells W) W.admits { bounds with spare := 0 }, k.abort = h'.abort := by
    refine (show ∃ k : (S.side₁ H W L first trees n).Hides (S.tells W) W.admits _, k.abort = h'.abort from
      show ∃ k : (S.side₂ H W L first trees n).Hides (S.tells W) W.admits _, k.abort = h'.abort from ?_)
    rw [linked_eq]
    exact relink_hides (S.both_law H W L first trees n) (S.held_relink H W L first trees n) (fun _ => Eq.trans (b := 1) rfl rfl) h' fun _ _ => rfl
  choose after same using after
  subst e
  let opened (coins : ℕ → SetupCoins) (i : ℕ) := if i = 0 then S.atLink.model.openedOnce (coins 0).tosses else S.atLink.safe.openedOnce (coins 1).tosses
  let g coins := List.map markOffline ∘ Iop.Proof.dressAll (S.atLink.laidAll (S.after H L) S.bareKinds id first) coins
  refine ⟨{
    after := fun n _ => after n
    abort := fun n _ => (same n).le.trans le
    places := fun _ _ => opened
    few := fun _ _ coins i => by unfold opened; split; exacts [(S.atLink.model.openedOnce_le _).trans (each false).1, (S.atLink.safe.openedOnce_le _).trans (each true).1]
    law := fun _ string coins known => ((S.at string).simulateLinks H L (Iop.Proof.bareCoins coins) known).map (g coins)
    link := fun n _ w string setup coins r shown before small => ?_
    leaves := fun n _ w string setup coins r before => unguessable_none fun fresh (i, position) => ?_ }⟩
  · intro cut known
    have k : known = _ := congrArg (cut fun i copy => if copy = 0 then opened coins i else ∅)
      ((offline_ofUnsalted (S.clad H W S.bareKinds id id first) trees (2 ^ 35) first w string setup r).trans (Iop.Proof.offline_dress apart first w string setup r.1))
    have answer : System.answerIn known = S.model.scheme.answer string w.1 (S.model.tailOf _ r.1.1 0) (digestBytes (coins 0).point) := by
      rw [k, (before.same 0).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 0).root) (length_digestBytes (setup 0).point)).2
    have answer' : System.answerIn known.tail = (S.at string).safe.scheme.answer string (W.load string w).2 (S.safe.tailOf _ r.1.2 0) (digestBytes (coins 1).point) := by
      rw [k, (before.same 1).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 1).root) (length_digestBytes (setup 1).point)).2
    obtain ⟨a, ea, ha⟩ := S.atLink.model.link_view (S.atLink.plansOf (S.after H L) false) (W.atLink S).model (sides yes').1 (planSides (S := S.atLink) plans').1 (each false).2 w.1 (total'.1 _).1 given string (Iop.Proof.bareCoins coins 0) r.1.1
      (System.tableIn known) (shown 0) (small 0) fun place mem => by
        rw [k]
        change (if place ∈ S.atLink.model.openedOnce (coins 0).tosses then if 0 ≤ 1 ∧ place < S.code.n then _ else [] else []) = _
        erw [if_pos mem]
        exact ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl
    obtain ⟨b, eb, hb⟩ := (S.atLink.at string).safe.link_view (S.atLink.plansOf (S.after H L) true) ((W.atLink S).safe string) (sides yes').2 (planSides (S := S.atLink) plans').2 (each true).2 (W.load string w).2 (total'.2.1 _ _).1 guardWord string (Iop.Proof.bareCoins coins 1) r.1.2
      (System.tableIn known.tail) (shown 1) (small 1) fun place mem => by
        rw [k]
        change (if place ∈ S.atLink.safe.openedOnce (coins 1).tosses then if 0 ≤ 1 ∧ place < S.guard.code.n then _ else [] else []) = _
        erw [if_pos mem]
        exact ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl
    have law : (S.at string).simulateLinks H L (Iop.Proof.bareCoins coins) known = (PMF.uniformOfFintype (S.Both H)).map fun t => [a t.1, b t.2] := by
      refine (congrArg₂ (fun u v : PMF (List (Iop.Offline ℕ)) => u.bind fun a => v.map (a ++ ·)) (answer ▸ ea) (answer' ▸ eb)).trans ?_
      simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      rfl
    let honest := (S.atLink.customs (S.after H L) (W.atLink S) S.bareKinds id id first).honest
    let cut₀ (l : List (Iop.Offline ℕ)) := l.zipIdx.map fun (one, i) => one.at (shown i)
    have base : Dominated (PMF.uniformOfFintype (S.Both H)) (fun t => honest.KeptOffline first w string (Iop.Proof.bareCoins coins) (S.renewBoth H r.1 t))
        (fun t => cut₀ (honest.offline first w string (Iop.Proof.bareCoins coins) (S.renewBoth H r.1 t))) (((S.at string).simulateLinks H L (Iop.Proof.bareCoins coins) known).map cut₀) :=
      dominated_seeds law.symm fun t kept => congrArg₂ (fun u v => [u, v]) (ha t.1 (kept (_, 0) (.head _))) (hb t.2 (kept (_, 1) (.tail _ (.head _))))
    have comm (x) : cut shown (g coins x) = g coins (cut₀ x) := (cut_mark shown _).trans (congrArg _ (Iop.Proof.cut_dressAll ..))
    have := System.dominated_comm (law' := lawOf (CodeToy.uniform (S.Both H))) (CodeToy.map_uniform _) base comm
    refine fun seen => le_trans (Iop.Proof.event_mono fun f _ m => ?_) ((dominated_withSalts (trees := trees) (leaves := 2 ^ 35) (first := 32) (fun _ => rfl) fun _ => rfl).2 this seen)
    have kept := S.kept_linked H W L first trees n first w string coins (r, f) m.1
    rw [kept_ofUnsalted] at kept
    refine ⟨(Iop.Proof.kept_dress apart' ..).1 kept, .trans ?_ m.2⟩
    exact (comm _).symm.trans (congrArg (cut shown) ((S.offline_linked H W L first trees n first w string coins (r, f)).trans (congrArg (List.map markOffline)
      ((offline_ofUnsalted (S.atLink.clad (S.after H L) (W.atLink S) S.bareKinds id id first) trees (2 ^ 35) first w string coins (S.both H (r, f))).trans (Iop.Proof.offline_dress apart' first w string coins _)))).symm)
  · refine (congrArg (fun l : List (Held ℕ) => (l[i]?.map (Held.play · (coins i).tosses)).bind (Play.part · position)) (S.held_linked H W L first trees n first w string coins (r, fresh))).trans ?_
    have key (R : System p) (P V w t c answer s) (x : Held ℕ) (y : R.accepts) (e : x.attempts = tries R P V w c t) (a : x.anchor.1 = given) (b : x.sealed.1 = dom)
        (d : (x.sealed.2.2 0).2 = digestBytes c.root ++ digestBytes c.point ++ answer) : ((markHeld (Held.salted x s)).play c.tosses).part position = none :=
      have d : Iop.Proof.Dressed R.schemeLayout c x ⟨Iop.Proof.bareWord x.anchor, fun n => Iop.Proof.bareWord (x.copy n), x.copies, answer, R.attemptOnce P V false w t false (digestBytes c.point)⟩ :=
        ⟨rfl, fun _ => rfl, rfl, b, d, ⟨_, by rw [e]; rfl, .self⟩, fun k => absurd (k.trans a) (show dom ≠ given by decide),
          (R.once_follows P V y w t false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩, fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj⟩
      (congrFun (Held.play_salted x s c.tosses).leaves.1 position).trans ((congrFun (Iop.Proof.leaves_alike (d.play _)).1 position).trans (part_salted R _ _ _ _))
    rcases i with _ | _ | i
    exacts [key S.atLink.model _ _ _ _ _ _ _ _ (sides yes').1 rfl rfl rfl rfl, key (S.atLink.at string).safe _ _ _ _ _ _ _ _ (sides yes').2 rfl rfl rfl rfl, rfl]

include yes small plans links total in
/-- **Zero knowledge with links**, towards clients, with bit checks, at all weights and safeguards, by one simulator, while the links fit the spare places of the words. -/
theorem zeroKnowledgeWithLinks (rare : S.Seldom H W S.bareKinds id id first ε) (rare' : S.atLink.Seldom (S.after H L) (W.atLink S) S.bareKinds id id first ε)
    (budget : LinkBudget) (room : budget.links * L.opens ≤ H.spare) (turns queries bitChecks : ℕ) (x : S.Secrets) :
    let trees := max S.forest S.atLink.forest; let honest := S.dressed H W first trees; let later := S.later H W L first trees
    ZeroKnowledgeBy ((honest.linkingSimulator later fun _ => none).within budget) ((honest.linkingService later x).within budget) (leakWithLinks (S.tells W x))
      (Limits.withLinks ⟨W.admits, turns, queries, bitChecks⟩) (S.linkError H ε budget turns queries) := by
  intro trees
  have yes' : S.atLink.passes := Pair.atLink_passes yes (some_rule plans total)
  obtain ⟨⟨h, e⟩, form⟩ := laidHides first trees yes plans total rare small (below_left _ S.atLink.toPair.sizes) (le_max_left _ _)
  obtain ⟨⟨h', e'⟩, form'⟩ := laidHides (S := S.atLink) first trees yes' (of_decide_eq_true links).1 (atLink_meets total) rare' small (below_right S.toPair.sizes _) (le_max_right _ _)
  obtain ⟨k⟩ := hidesLinks first trees yes plans links total rfl h h' (e'.trans e.symm).le budget.links
  rw [later_eq]
  exact Twin2.atAllL (S.dressed H W first trees) (S.later' H W L first trees) ⟨W.admits, turns, queries, bitChecks⟩ budget h form k
    (S.formLinks H W L first _ yes yes' _ (le_max_left _ _) (le_max_right _ _) (below_right _ _) form') room (.inr rfl) x trivial
include yes plans links one total in
set_option maxHeartbeats 1000000 in
/-- **Completeness with links**, with proofs of work of up to 32 bits, where searches find: a request in the relation passes its client's check, and the bit check reads a verdict off every slot,
the right one at such a request. -/
theorem servesWithLinks (right : S.Rights)
    (light : ∀ second, S.toils second 32) (light' : ∀ second, S.atLink.toils second 32) (hash : Hash) (finds : SearchesFind hash) (x mode) (r fresh : S.Both H × Salts) (tape : S.Reel H × Salts)
    (full : r.2.Full 32 ∧ fresh.2.Full 32 ∧ tape.2.Full 40) (requests) (admits : W.admits mode requests) (names : ℕ → Bytes) :
    let honest := S.dressed H W first trees; let later := S.later H W L first trees
    let protocol : LinkedProtocol S.model.Weights S.Bare ℕ := ⟨S.firstAt H mode, later.links mode⟩
    let committers := honest.committers mode x r; let prover := later.strategy mode x r fresh tape (System.texts requests)
    let made := (protocol.proveAfter committers ((later.provers mode x r number fresh).map some some) prover names).evaluate hash
    let c := protocol.commitment hash committers
    (∀ i request, requests[i]? = some request → S.relation x.1 mode request.prompt request.output → (protocol.check false c request.prompt request.output (made i).1).run.evaluate hash = some ()) ∧
    ∃ verdicts : ℕ → ℕ, Check.at hash (protocol.bitCheckLinked protocol.links (c, (made 0).1.1.safeguardCommitment)
        { (made 0).1.1 with client := [] } (made 0).1.2 ((List.range S.slots).map fun slot => (made slot).2) (none, none) (none, none)) = some ((List.range S.slots).map fun i => (i, verdicts i)) ∧
      ∀ i request, requests[i]? = some request → S.relation x.1 mode request.prompt request.output → S.IsRight mode x.1.1 x.2.1 request.prompt request.output (verdicts i) := by
  intro honest later protocol committers prover made c
  have yes' : S.atLink.passes := Pair.atLink_passes yes (some_rule plans total)
  let iop := S.strings.at (T := S.honestKinds H S.bareKinds id) mode; let workers := (S.customs H W S.bareKinds id id first).honest
  let bare := workers.prover mode x (S.renewBoth H r.1 fresh.1) tape.1 (System.texts requests); let l := S.linkers H W L x r.1 fresh.1
  have fit := S.fitsFound H W S.bareKinds id id yes light mode x (S.renewBoth H r.1 fresh.1) tape.1 (System.texts requests) 0 (Nat.zero_le _)
  obtain ⟨-, -, batch, seated⟩ := S.atLink.complete (S.after H L) (W.atLink S) S.bareKinds id id first yes' (of_decide_eq_true links).1 (atLink_settled one) (atLink_meets total) right
    x mode (S.renewBoth H r.1 fresh.1) tape.1 requests admits
  have start (g) : (S.toPair.atLink.side g).start false = (S.toPair.side g).start false := (congrArg (·.start false) (S.toPair.side_atLink g)).trans (Programs.atLink_start _ _)
  have e₁ : S.atLink.model.proofOnce = S.model.proofOnce := by funext t a b; unfold System.proofOnce; erw [start false]; rfl
  have e₂ (s) : (S.atLink.at s).safe.proofOnce = (S.at s).safe.proofOnce := by funext t a b; unfold System.proofOnce; erw [start true]; rfl
  have found {property} (a : Iop.Protocol.AcceptsBatch _ ((S.atLink.customs (S.after H L) (W.atLink S) S.bareKinds id id first).honest.committers mode x (S.renewBoth H r.1 fresh.1))
      ((S.atLink.customs (S.after H L) (W.atLink S) S.bareKinds id id first).honest.prover mode x (S.renewBoth H r.1 fresh.1) tape.1 (System.texts requests)) property) :
      (iop.after (some l.1, some l.2)).AcceptsBatch ⟨(workers.committers mode x r.1).model.via (some l.1), Iop.viaIfAny (some l.2) _ (workers.committers mode x r.1).safeguard⟩
        ⟨bare.copy, bare.entry, bare.attempt⟩ property := fun string coins => by
      obtain ⟨u, v, w⟩ := a string coins
      refine ⟨u, v, fun point second h => ⟨(w point second h).1, ?_⟩⟩
      have := (w point second h).2
      change Iop.Verifier.Accepts _ _ (S.atLink.model.proofOnce _ _ _) _ _ at this
      rw [e₁] at this
      refine Iop.Proof.Found.accepts_more (Name := ℕ) (fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, nofun, ?_⟩) _ this
      rintro _ ⟨⟩
      obtain ⟨u, v, w⟩ := k.2.2.2.2.2 _ rfl
      refine ⟨u, v, fun point second h => ⟨(w point second h).1, ?_⟩⟩
      have := (w point second h).2
      change Iop.Verifier.Accepts _ _ ((S.atLink.at string).safe.proofOnce _ _ _) _ _ at this
      rw [e₂] at this
      exact this
  obtain ⟨checks, bitChecks⟩ := Iop.Proof.both_served (iop := iop) (committers := workers.committers mode x r.1) (a := l.1) (b := l.2) (own := fresh.2) (own' := upper fresh.2) finds fit
    ⟨full.1, full.2.2, full.2.1, fun _ => (full.2.1 _).trans (Iop.Proof.length_zero32 _)⟩ rfl (fun second j => ⟨by
      have := (S.atLink.model.low' false _ j).2 _ ((of_decide_eq_true (light' second)).1 false)
      erw [S.side_layout false] at this; exact this, by
      have := (S.atLink.safe.low' false _ j).2 _ ((of_decide_eq_true (light' second)).1 true)
      erw [S.side_layout true] at this; exact this⟩) (of_decide_eq_true yes).2.1 (fun string =>
    ⟨System.once_accepts (next := fun _ _ => True) (sides yes).1 (planSides plans).1 ⟨(one []).1.1.1, nofun⟩ total.1 given string x.1 r.1.1 fun _ _ => trivial, by
      rintro _ ⟨⟩; exact S.accepts (next := fun _ _ => True) H W yes plans one total x r.1.2 string fun _ _ => trivial⟩) names
  refine ⟨fun i request entry rel => ?_, ?_⟩
  · obtain ⟨a, b, lt, d⟩ := seated i request entry rel
    have := checks i rfl ⟨lt, found d⟩
    erw [a, b] at this
    exact this
  · obtain ⟨outcome, holds, reads⟩ := bitChecks _ (found batch) fun _ _ => writeLeaf_length _ _
    choose! v hv using fun slot lt => (holds slot lt).2
    refine ⟨v, Eq.trans (by exact reads) ?_, fun i request entry rel => ?_⟩
    · have (l : List ℕ) (f : ℕ → Option ℕ) (h : ∀ i ∈ l, f i = some (v i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v i)) := by induction l <;> simp_all
      exact this _ _ fun i m => (hv i (List.mem_range.1 m)).1
    · obtain ⟨a, b, lt, -⟩ := seated i request entry rel
      exact a ▸ b ▸ (hv i lt).2 (a.symm ▸ b.symm ▸ rel)
end Spun
end KL
