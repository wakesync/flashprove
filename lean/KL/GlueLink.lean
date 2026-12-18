-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueLink.lean: links for honest sides whose tables are part of the secrets. The proof of linkView is that of KL/IndexLink, at one pair of secrets. -/
import KL.GlueSpun
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat Classical
namespace Spun
open _root_.KL.Guarded (sides planSides tries both renewBoth_uniform)
variable {p : ℕ} [Big p] {S : Spun p} {H : PairPlans} {W : S.Witnesses} {L : PairLinks} (first : S.Mode) (trees number : ℕ) {ε : ℝ≥0∞}
theorem Owes.rule {x} (k : S.Owes H W x) (g) : 0 < (S.toPair.side g).once.rules.length := by
  cases g
  exacts [(List.length_map _).symm.trans_gt (Nat.zero_lt_of_lt k.1.1), (List.length_map _).symm.trans_gt (Nat.zero_lt_of_lt (k.2 []).1)]
theorem Owes.atLink {x} (k : S.Owes H W x) : S.atLink.Owes (S.after H L) (W.atLink S) x := by
  have owed (R : Programs) (P : Plans) (K d) (lt : d < R.once.rules.length) : (P.atLink R K).owed R.atLink false d = P.owed R false d := by
    change Props.add ((R.once.rules.map fun _ => {}).getD _ {}) (((List.range _).map _).getD _ {}) = _
    simp [lt, Props.add]
  refine ⟨?_, fun s => ?_⟩
  · have lt := k.1.1.trans_eq (List.length_map _)
    exact ⟨lt.trans_eq ((List.length_map _).symm.trans (List.length_map _).symm), (owed S.toPrograms H.toPlans L.model _ lt).symm ▸ k.1.2⟩
  · have lt := (k.2 s).1.trans_eq (List.length_map _)
    exact ⟨lt.trans_eq ((List.length_map _).symm.trans (List.length_map _).symm), (owed S.guard H.guard L.guard _ lt).symm ▸ (k.2 s).2⟩
theorem Totals.atLink (k : S.Totals H W) : S.atLink.Totals (S.after H L) (W.atLink S) := by
  have owed (R : Programs) (P : Plans) (K d) (lt : d < R.once.rules.length) : (P.atLink R K).owed R.atLink false d = P.owed R false d := by
    change Props.add ((R.once.rules.map fun _ => {}).getD _ {}) (((List.range _).map _).getD _ {}) = _
    simp [lt, Props.add]
  refine ⟨fun w => ?_, fun s w => ?_⟩
  · have lt := (k.1 w).1.trans_eq (List.length_map _)
    exact ⟨lt.trans_eq ((List.length_map _).symm.trans (List.length_map _).symm), (owed S.toPrograms H.toPlans L.model _ lt).symm ▸ (k.1 w).2.1, nofun⟩
  · have lt := (k.2 s w).1.trans_eq (List.length_map _)
    exact ⟨lt.trans_eq ((List.length_map _).symm.trans (List.length_map _).symm), (owed S.guard H.guard L.guard _ lt).symm ▸ (k.2 s w).2.1, nofun⟩
variable (S) in
def linkOpened (coins : ℕ → SetupCoins) (i : ℕ) := if i = 0 then S.atLink.model.openedOnce (coins 0).tosses else S.atLink.safe.openedOnce (coins 1).tosses
variable (S H L) in
def linkLaw (string coins known) := ((S.at string).simulateLinks H L (Iop.Proof.bareCoins coins) known).map (List.map markOffline ∘ Iop.Proof.dressAll (S.atLink.laidAll (S.after H L) S.bareKinds id first) coins)
set_option maxHeartbeats 800000 in
theorem linkView (yes : S.passes) (links : L.passes S.toPair H) {w} (total : S.Owes H W w) (n string setup coins r) (before : ∀ i, (coins i).root = (setup i).root ∧ (coins i).point = (setup i).point) :
    let honest := S.dressed H W first trees; let later := S.later' H W L first trees
    (∀ shown : ℕ → ℕ → Finset ℕ, (∀ i copy, (shown i copy).card ≤ if copy = 0 then 0 else H.opens * H.serves) →
    let cut (places : ℕ → ℕ → Finset ℕ) (files : List (Offline ℕ)) := files.zipIdx.map fun (one, i) => one.at (places i)
    let known := cut (fun i copy => if copy = 0 then S.linkOpened coins i else ∅) (honest.offline first w string setup r)
    Dominated (lawOf later.draw) (fun fresh => (honest.afterLink later n fresh).KeptOffline first w string coins r)
      (fun fresh => cut shown ((honest.afterLink later n fresh).offline first w string coins r)) ((S.linkLaw H L first string coins known).map (cut shown))) ∧
    ∀ fresh i position, ((((honest.afterLink later n fresh).held first w string coins r)[i]?).map (@Held.play ℕ instDecidableEqNat · (coins i).tosses)).bind (Play.part · position) = none := by
  have yes' : S.atLink.passes := Pair.atLink_passes yes total.rule
  have total' := total.atLink (L := L)
  obtain ⟨plans', each⟩ := of_decide_eq_true links
  have apart := S.setApart H W S.bareKinds id id first yes
  have apart' := S.atLink.setApart (S.after H L) (W.atLink S) S.bareKinds id id first yes'
  let opened := S.linkOpened
  let g coins := List.map markOffline ∘ Iop.Proof.dressAll (S.atLink.laidAll (S.after H L) S.bareKinds id first) coins
  refine ⟨fun shown small => ?_, fun fresh i position => ?_⟩
  · intro cut known
    have k : known = _ := congrArg (cut fun i copy => if copy = 0 then opened coins i else ∅)
      ((offline_ofUnsalted (S.clad H W S.bareKinds id id first) trees (2 ^ 35) first w string setup r).trans (Iop.Proof.offline_dress apart first w string setup r.1))
    have answer : System.answerIn known = S.model.scheme.answer string w.1 (S.model.tailOf _ r.1.1 0) (digestBytes (coins 0).point) := by
      rw [k, (before 0).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 0).root) (length_digestBytes (setup 0).point)).2
    have answer' : System.answerIn known.tail = (S.at string).safe.scheme.answer string (W.load string w).2 (S.safe.tailOf _ r.1.2 0) (digestBytes (coins 1).point) := by
      rw [k, (before 1).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 1).root) (length_digestBytes (setup 1).point)).2
    obtain ⟨a, ea, ha⟩ := S.atLink.model.link_view (S.atLink.plansOf (S.after H L) false) (W.atLink S).model (sides yes').1 (planSides (S := S.atLink) plans').1 (each false).2 w.1 total'.1.1 given string (Iop.Proof.bareCoins coins 0) r.1.1
      (System.tableIn known) (shown 0) (small 0) fun place mem => by
        rw [k]
        change (if place ∈ S.atLink.model.openedOnce (coins 0).tosses then if 0 ≤ 1 ∧ place < S.code.n then _ else [] else []) = _
        erw [if_pos mem]
        exact ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl
    obtain ⟨b, eb, hb⟩ := (S.atLink.at string).safe.link_view (S.atLink.plansOf (S.after H L) true) ((W.atLink S).safe string) (sides yes').2 (planSides (S := S.atLink) plans').2 (each true).2 (W.load string w).2 (total'.2 _).1 guardWord string (Iop.Proof.bareCoins coins 1) r.1.2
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
namespace Band
variable {X : Type} (B : S.Band X) (H L)
def atLink : S.atLink.Band X := ⟨fun y => (B.tables y).atLink S, B.secret, B.hold, B.holds, B.blank, B.Valid⟩
def laterIn (layout layout' : Iop.SchemeLayout ℕ) : LinkStrategies (T := S.dressedTypes H) (S.firstAt H) X fun _ => S.Reel H × Salts where
  links mode := (S.strings.at (T := S.honestKinds H S.bareKinds id) mode).links (S.laidAll H S.bareKinds id mode)
  Fresh := S.Both H × Salts
  draw := withSalts (CodeToy.uniform (S.Both H)) trees (2 ^ 35) 32
  provers m y := (S.laterIn H (B.tables y) L first trees layout layout').provers m (B.secret y)
  strategy mode y r fresh := (B.dressed H first trees).strategy mode y (S.renewBoth H r.1 fresh.1, r.2)
abbrev later := B.laterIn H L first trees S.model.schemeLayout S.guardLayout
abbrev later' := B.laterIn H L first trees S.atLink.model.schemeLayout S.atLink.guardLayout
theorem later_eq : B.later H L first trees = B.later' H L first trees := by
  have a : S.model.schemeLayout.proof true = S.atLink.model.schemeLayout.proof true := funext fun s => by
    show S.model.layoutOf false _ = S.atLink.model.layoutOf false _
    unfold System.layoutOf; erw [S.side_layout false s]; rfl
  have b : S.guardLayout.proof true = S.atLink.guardLayout.proof true := funext fun s => by
    show S.safe.layoutOf false _ = S.atLink.safe.layoutOf false _
    unfold System.layoutOf; erw [S.side_layout true s]; rfl
  simp only [later, later', laterIn, Spun.laterIn, Iop.LinkProver.laidOut, a, b]; rfl
abbrev asOnce := B.atLink.dressed (S.after H L) first trees
abbrev linkedSide := (B.dressed H first trees).atLink (B.later' H L first trees) number
abbrev linkPart (mode : S.Mode) : Committed ℕ S.model.Weights × Option (Committed ℕ S.Bare) := let P := (B.later' H L first trees).after mode; (P.model, P.safeguard)
def side₁ : Honest (T := S.linkTypes H) (upon (T := S.dressedTypes H) (Q := S.firstAt H) (B.linkPart H L first trees)) X (fun _ => S.Reel H × Salts) ℕ := B.linkedSide H L first trees number
def side₂ : Honest (T := S.linkTypes H) (upon (T := S.dressedTypes H) (Q := S.onceAt H L) (B.linkPart H L first trees)) X (fun _ => S.Reel H × Salts) ℕ := B.side₁ H L first trees number
set_option maxHeartbeats 1000000 in
theorem linked_eq : B.side₂ H L first trees number = relink (T := S.dressedTypes H) (B.asOnce H L first trees) (B.linkPart H L first trees)
    (B.side₂ H L first trees number).sample (B.side₂ H L first trees number).committers (S.both H) :=
  relink_of (T := S.dressedTypes H) (Q := S.onceAt H L) (B := B.asOnce H L first trees) (B.side₂ H L first trees number) (S.both H) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) rfl fun m s r t q => by
    have e {x y : (upon (T := S.dressedTypes H) (Q := S.onceAt H L) (B.linkPart H L first trees) m).Prover} (a : x.copy = y.copy) (b : x.free = y.free) (c : x.seat = y.seat) (d : x.attempts = y.attempts) : x = y := by
      cases x; cases y; simp_all
    exact e (Eq.trans (b := 1) rfl rfl) (Eq.trans (b := littleEndian 32 0) rfl rfl) rfl rfl
theorem held₁ (mode w string coins r) : @Eq (List (Held ℕ)) ((B.side₁ H L first trees number).held mode w string coins r) ((S.linkedSide H (B.tables w) L first trees number).held mode (B.secret w) string coins r) := rfl
theorem held₂ (mode w string coins r) : @Eq (List (Held ℕ)) ((B.side₂ H L first trees number).held mode w string coins r) ((B.side₁ H L first trees number).held mode w string coins r) := rfl
theorem held_relink (mode w string coins r) : (relink (T := S.dressedTypes H) (B.asOnce H L first trees) (B.linkPart H L first trees)
    (B.side₂ H L first trees number).sample (B.side₂ H L first trees number).committers (S.both H)).held mode w string coins r =
    ((B.asOnce H L first trees).held mode w string coins (S.both H r)).map markHeld :=
  (congrArg (Honest.held · mode w string coins r) (B.linked_eq H L first trees number)).symm.trans
    ((B.held₂ H L first trees number mode w string coins r).trans ((B.held₁ H L first trees number mode w string coins r).trans (S.held_both H _ L first trees number mode _ string coins r)))
set_option maxHeartbeats 1000000 in
theorem formLinks (yes : S.passes) (yes' : S.atLink.passes) (some : 0 < S.slots) {sizes} (links) (big : S.forest ≤ trees) (big' : S.atLink.forest ≤ trees) (le : SizesBelow S.atLink.toPair.sizes sizes) (admits) :
    (B.dressed H first trees).FormLinks (B.later' H L first trees) links admits sizes :=
  have a y := S.formLinks H { B.tables y with admits _ _ := True } L first trees yes yes' links big big' le (form_ofUnsalted
    (small_mono (S.atLink.cladSmall (S.after H L) _ S.bareKinds id id first yes' some _) le) (within_mono (S.atLink.cladWithin (S.after H L) _ S.bareKinds id id first yes') big'))
  ⟨fun n i => have a y := (a y).after n i
    ⟨⟨(a B.blank).draws, fun _ _ _ => rfl, (a B.blank).slots, fun y s c k => (a y).offline _ s c ⟨.inl trivial, k.2⟩,
      fun b k => (a b.secrets).online ⟨B.secret b.secrets, b.string, b.batch, b.coins, b.randomness⟩ ⟨.inl ⟨trivial, trivial⟩, k.2⟩⟩, fun y => (a y).saltsOffline _, fun m y => (a y).saltsOnline m _⟩,
    fun y => (a y).saltsBefore _, fun n i y => (a y).saltsOfLink n i _⟩
variable {B H L} {admits} (yes : S.passes) (some : 0 < S.slots) (plans : H.passes S.toPair) (links : L.passes S.toPair H) (one : S.Settled) (total : B.Meets H admits)
include total in
theorem Meets.atLink : B.atLink.Meets (S.after H L) admits := ⟨fun y v => ⟨(total.1 y v).1.atLink, (total.1 y v).2⟩, ⟨total.2.1.atLink, total.2.2⟩, let ⟨_, t⟩ := total.3; ⟨_, t.atLink⟩⟩
include yes links total in
set_option maxHeartbeats 800000 in
theorem hidesLinks {bounds} (e : bounds = ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩) (h : (B.dressed H first trees).Hides B.tells admits bounds)
    (h' : (B.asOnce H L first trees).Hides B.tells admits { bounds with spare := 0 }) (le : h'.abort ≤ h.abort) (count) :
    Nonempty ((B.dressed H first trees).HidesLinks (B.later' H L first trees) h count L.opens) := by
  have each := (of_decide_eq_true links).2
  have after (n) : ∃ k : (B.linkedSide H L first trees n).Hides B.tells admits { bounds with spare := 0 }, k.abort = h'.abort := by
    refine (show ∃ k : (B.side₁ H L first trees n).Hides B.tells admits _, k.abort = h'.abort from show ∃ k : (B.side₂ H L first trees n).Hides B.tells admits _, k.abort = h'.abort from ?_)
    rw [linked_eq]
    exact relink_hides (S.both_law H (B.tables B.blank) L first trees n) (B.held_relink H L first trees n) (fun _ => Eq.trans (b := 1) rfl rfl) h' fun _ _ => rfl
  choose after same using after
  subst e
  exact ⟨{
    after := fun n _ => after n
    abort := fun n _ => (same n).le.trans le
    places := fun _ _ => S.linkOpened
    few := fun _ _ coins i => by unfold linkOpened; split; exacts [(S.atLink.model.openedOnce_le _).trans (each false).1, (S.atLink.safe.openedOnce_le _).trans (each true).1]
    law := fun _ => S.linkLaw H L first
    link := fun n _ w string setup coins r shown before small => (linkView first trees yes links (total.owes before.starts.1) n string setup coins r before.same).1 shown small
    leaves := fun n _ w string setup coins r before => unguessable_none fun fresh (i, position) => (linkView first trees yes links (total.owes before.starts.1) n string setup coins r before.same).2 fresh i position }⟩
include yes some plans links one total
variable {certs tails tails'} (hopes : H.hopeful S.toPair certs tails) (hopes' : (S.after H L).hopeful S.atLink.toPair certs tails') (far : Tailed S.toGround certs) (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε)
include hopes hopes' far rare
/-- All that the compiler's theorems with links ask. -/
theorem linked {sizes} (le : SizesBelow S.toPair.sizes sizes) (le' : SizesBelow S.atLink.toPair.sizes sizes) (big : S.forest ≤ trees) (big' : S.atLink.forest ≤ trees) (count) :
    let honest := B.dressed H first trees; let later := B.later H L first trees
    (∃ h : honest.Hides B.tells admits ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩, h.abort = (fun _ => ε) ∧ Nonempty (honest.HidesLinks later h count L.opens)) ∧ honest.Form admits sizes ∧ honest.FormLinks later count admits sizes := by
  have yes' : S.atLink.passes := Pair.atLink_passes yes total.blank.1.rule
  obtain ⟨⟨h, e⟩, form⟩ := laidHides first yes plans one total hopes far rare.1 some le big
  obtain ⟨⟨h', e'⟩, -⟩ := laidHides (S := S.atLink) first yes' (of_decide_eq_true links).1 (atLink_settled one) total.atLink hopes' far rare.2 some le' big'
  rw [later_eq]
  exact ⟨⟨h, e, hidesLinks first trees yes links total rfl h h' (e'.trans e.symm).le count⟩, form, B.formLinks H L first trees yes yes' some count big big' le' admits⟩
end Band
end Spun
end KL
