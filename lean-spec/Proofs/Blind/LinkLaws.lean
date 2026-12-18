-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Prover.Source

/-! The implementation's two proofs that links hide, word for word, with the laws that they use put in the statement. -/

noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat Classical
open _root_.KL.Guarded (sides planSides tries both renewBoth_uniform)
variable {p : ℕ} [Big p]

def Spun.linkPlaces (S : Spun p) (_ : ℕ) (_ : List Bytes) (coins : ℕ → SetupCoins) (i : ℕ) : Finset ℕ :=
  if i = 0 then S.atLink.model.openedOnce (coins 0).tosses else S.atLink.safe.openedOnce (coins 1).tosses
def Spun.lawOfLinks (S : Spun p) (H : PairPlans) (L : PairLinks) (layout : Iop.ProtocolLayout ℕ) (_ : ℕ) (string : List Bytes) (coins : ℕ → SetupCoins)
    (known : List (Offline ℕ)) : PMF (List (Offline ℕ)) :=
  ((S.at string).simulateLinks H L (Iop.Proof.bareCoins coins) known).map (List.map markOffline ∘ Iop.Proof.dressAll layout coins)

namespace Spun
variable {S : Spun p} {H : PairPlans} {W : S.Witnesses} {L : PairLinks} {ε : ℝ≥0∞} (first : S.Mode) (trees : ℕ)
  (yes : S.passes) (plans : H.passes S.toPair) (links : L.passes S.toPair H) (total : S.Meets H W)
include yes plans links total in
set_option maxHeartbeats 800000 in
theorem hidesLinksBy {bounds} (e : bounds = ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩) (h : (S.dressed H W first trees).Hides (S.tells W) W.admits bounds)
    (h' : (S.asOnce H W L first trees).Hides (S.tells W) W.admits { bounds with spare := 0 }) (le : h'.abort ≤ h.abort) (count) :
    ∃ q : (S.dressed H W first trees).HidesLinks (S.later' H W L first trees) h count L.opens,
      q.places = S.linkPlaces ∧ HEq q.law (S.lawOfLinks H L (S.atLink.laidAll (S.after H L) S.bareKinds id first)) := by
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
    leaves := fun n _ w string setup coins r before => unguessable_none fun fresh (i, position) => ?_ }, rfl, HEq.rfl⟩
  · intro cut known
    have k : known = _ := congrArg (cut fun i copy => if copy = 0 then opened coins i else ∅)
      ((offline_ofUnsalted (S.clad H W S.bareKinds id id first) trees (2 ^ 35) first w string setup r).trans (Iop.Proof.offline_dress apart first w string setup r.1))
    have answer : System.answerIn known = S.model.scheme.answer string w.1 (S.model.tailOf _ r.1.1 0) (digestBytes (coins 0).point) := by
      rw [k, (before.same 0).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 0).root) (length_digestBytes (setup 0).point)).2
    have answer' : System.answerIn known.tail = (S.at string).safe.scheme.answer string (W.load string w).2 (S.safe.tailOf _ r.1.2 0) (digestBytes (coins 1).point) := by
      rw [k, (before.same 1).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 1).root) (length_digestBytes (setup 1).point)).2
    obtain ⟨a, ea, ha⟩ := S.atLink.model.link_view (S.atLink.plansOf (S.after H L) false) (W.atLink S).model (sides yes').1 (planSides (S := S.atLink) plans').1 (each false).2 w.1 (total'.1 _).1 KL.given string (Iop.Proof.bareCoins coins 0) r.1.1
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
    have key (R : System p) (P V w t c answer s) (x : Held ℕ) (y : R.accepts) (e : x.attempts = tries R P V w c t) (a : x.anchor.1 = KL.given) (b : x.sealed.1 = dom)
        (d : (x.sealed.2.2 0).2 = digestBytes c.root ++ digestBytes c.point ++ answer) : ((markHeld (Held.salted x s)).play c.tosses).part position = none :=
      have d : Iop.Proof.Dressed R.schemeLayout c x ⟨Iop.Proof.bareWord x.anchor, fun n => Iop.Proof.bareWord (x.copy n), x.copies, answer, R.attemptOnce P V false w t false (digestBytes c.point)⟩ :=
        ⟨rfl, fun _ => rfl, rfl, b, d, ⟨_, by rw [e]; rfl, .self⟩, fun k => absurd (k.trans a) (show dom ≠ KL.given by decide),
          (R.once_follows P V y w t false _).avoids ⟨List.mem_cons_self, show dom ∉ [KL.given] by decide⟩, fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj⟩
      (congrFun (Held.play_salted x s c.tosses).leaves.1 position).trans ((congrFun (Iop.Proof.leaves_alike (d.play _)).1 position).trans (part_salted R _ _ _ _))
    rcases i with _ | _ | i
    exacts [key S.atLink.model _ _ _ _ _ _ _ _ (sides yes').1 rfl rfl rfl rfl, key (S.atLink.at string).safe _ _ _ _ _ _ _ _ (sides yes').2 rfl rfl rfl rfl, rfl]
end Spun

namespace Troupe
variable {I : Type} {C : Troupe p I} {L : PairLinks} {K : I → PairLinks} (first : C.Mode) (blank : C.Secrets) {V : C.Secrets → Prop} (trees : ℕ)
  {w b n : ℕ} {g ε : ℝ≥0∞} {admits : C.Mode → List ClientRequest → Prop} (k : C.Steady w b n g ε)
  (r' : (C.atLink L K).Steady w b n g ε) (links : L.passes C.S.toPair C.H)
include k r' links in
set_option maxHeartbeats 800000 in
theorem Steady.hidesLinksBy {bounds} (e : bounds = ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩) (h : (C.dressed first blank V trees).Hides (C.tells) admits bounds)
    (h' : (C.asOnce L K first blank V trees).Hides (C.tells) admits { bounds with spare := 0 }) (le : h'.abort ≤ h.abort) (count) :
    ∃ q : (C.dressed first blank V trees).HidesLinks (C.later' L first blank V trees) h count L.opens,
      q.places = Spun.linkPlaces C.S ∧ HEq q.law (Spun.lawOfLinks C.S C.H L ((C.atLink L K).laidAll first)) := by
  have yes' : (Spun.atLink C.S).passes := r'.one.base.1.passes
  obtain ⟨plans', each⟩ := of_decide_eq_true links
  have apart := k.setApart first blank (Valid := V)
  have apart' := r'.setApart first blank (Valid := V)
  have after (n) : ∃ k : (C.linkedSide L first blank V trees n).Hides (C.tells) admits { bounds with spare := 0 }, k.abort = h'.abort := by
    refine (show ∃ k : (C.side₁ L first blank V trees n).Hides (C.tells) admits _, k.abort = h'.abort from
      show ∃ k : (C.side₂ L K first blank V trees n).Hides (C.tells) admits _, k.abort = h'.abort from ?_)
    rw [linked_eq]
    exact relink_hides (C.both_law L K first blank V trees n) (C.held_relink L K first blank V trees n) (fun _ => Eq.trans (b := 1) rfl rfl) h' fun _ _ => rfl
  choose after same using after
  subst e
  let opened (coins : ℕ → SetupCoins) (i : ℕ) := if i = 0 then (Spun.atLink C.S).model.openedOnce (coins 0).tosses else (Spun.atLink C.S).safe.openedOnce (coins 1).tosses
  let g coins := List.map markOffline ∘ Iop.Proof.dressAll ((C.atLink L K).laidAll first) coins
  refine ⟨{
    after := fun n _ => after n
    abort := fun n _ => (same n).le.trans le
    places := fun _ _ => opened
    few := fun _ _ coins i => by unfold opened; split; exacts [((Spun.atLink C.S).model.openedOnce_le _).trans (each false).1, ((Spun.atLink C.S).safe.openedOnce_le _).trans (each true).1]
    law := fun _ string coins known => ((C.S.at string).simulateLinks C.H L (Iop.Proof.bareCoins coins) known).map (g coins)
    link := fun n _ w string setup coins r shown before small => ?_
    leaves := fun n _ w string setup coins r before => unguessable_none fun fresh (i, position) => ?_ }, rfl, HEq.rfl⟩
  · intro cut known
    have k : known = _ := congrArg (cut fun i copy => if copy = 0 then opened coins i else ∅)
      ((offline_ofUnsalted (C.clad first blank V) trees (2 ^ 35) first w string setup r).trans (Iop.Proof.offline_dress apart first w string setup r.1))
    have answer : System.answerIn known = C.S.model.scheme.answer string w.1 (C.S.model.tailOf _ r.1.1 0) (digestBytes (coins 0).point) := by
      rw [k, (before.same 0).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 0).root) (length_digestBytes (setup 0).point)).2
    have answer' : System.answerIn known.tail = (C.S.at string).safe.scheme.answer string (C.W.load string w).2 (C.S.safe.tailOf _ r.1.2 0) (digestBytes (coins 1).point) := by
      rw [k, (before.same 1).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 1).root) (length_digestBytes (setup 1).point)).2
    obtain ⟨a, ea, ha⟩ := (Spun.atLink C.S).model.link_view ((Spun.atLink C.S).plansOf (C.S.after C.H L) false) (C.W.atLink C.S).model (sides yes').1 (planSides (S := (Spun.atLink C.S)) plans').1 (each false).2 w.1 (r'.one.once.1 _).1 KL.given string (Iop.Proof.bareCoins coins 0) r.1.1
      (System.tableIn known) (shown 0) (small 0) fun place mem => by
        rw [k]
        change (if place ∈ (Spun.atLink C.S).model.openedOnce (coins 0).tosses then if 0 ≤ 1 ∧ place < C.S.code.n then _ else [] else []) = _
        erw [if_pos mem]
        exact ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl
    obtain ⟨b, eb, hb⟩ := ((Spun.atLink C.S).at string).safe.link_view ((Spun.atLink C.S).plansOf (C.S.after C.H L) true) ((C.W.atLink C.S).safe string) (sides yes').2 (planSides (S := (Spun.atLink C.S)) plans').2 (each true).2 (C.W.load string w).2 ((r'.1 string w).once.2 _).1 guardWord string (Iop.Proof.bareCoins coins 1) r.1.2
      (System.tableIn known.tail) (shown 1) (small 1) fun place mem => by
        rw [k]
        change (if place ∈ (Spun.atLink C.S).safe.openedOnce (coins 1).tosses then if 0 ≤ 1 ∧ place < C.S.guard.code.n then _ else [] else []) = _
        erw [if_pos mem]
        exact ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl
    have law : (C.S.at string).simulateLinks C.H L (Iop.Proof.bareCoins coins) known = (PMF.uniformOfFintype (C.S.Both C.H)).map fun t => [a t.1, b t.2] := by
      refine (congrArg₂ (fun u v : PMF (List (Iop.Offline ℕ)) => u.bind fun a => v.map (a ++ ·)) (answer ▸ ea) (answer' ▸ eb)).trans ?_
      simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      rfl
    let honest := ((C.atLink L K).customs first blank V).honest
    let cut₀ (l : List (Iop.Offline ℕ)) := l.zipIdx.map fun (one, i) => one.at (shown i)
    have base : Dominated (PMF.uniformOfFintype (C.S.Both C.H)) (fun t => honest.KeptOffline first w string (Iop.Proof.bareCoins coins) (C.S.renewBoth C.H r.1 t))
        (fun t => cut₀ (honest.offline first w string (Iop.Proof.bareCoins coins) (C.S.renewBoth C.H r.1 t))) (((C.S.at string).simulateLinks C.H L (Iop.Proof.bareCoins coins) known).map cut₀) :=
      dominated_seeds law.symm fun t kept => congrArg₂ (fun u v => [u, v]) (ha t.1 (kept (_, 0) (.head _))) (hb t.2 (kept (_, 1) (.tail _ (.head _))))
    have comm (x) : cut shown (g coins x) = g coins (cut₀ x) := (cut_mark shown _).trans (congrArg _ (Iop.Proof.cut_dressAll ..))
    have := System.dominated_comm (law' := lawOf (CodeToy.uniform (C.S.Both C.H))) (CodeToy.map_uniform _) base comm
    refine fun seen => le_trans (Iop.Proof.event_mono fun f _ m => ?_) ((dominated_withSalts (trees := trees) (leaves := 2 ^ 35) (first := 32) (fun _ => rfl) fun _ => rfl).2 this seen)
    have kept := C.kept_linked L K first blank V trees n first w string coins (r, f) m.1
    rw [kept_ofUnsalted] at kept
    refine ⟨(Iop.Proof.kept_dress apart' ..).1 kept, .trans ?_ m.2⟩
    exact (comm _).symm.trans (congrArg (cut shown) ((C.offline_linked L K first blank V trees n first w string coins (r, f)).trans (congrArg (List.map markOffline)
      ((offline_ofUnsalted ((C.atLink L K).clad first blank V) trees (2 ^ 35) first w string coins (C.S.both C.H (r, f))).trans (Iop.Proof.offline_dress apart' first w string coins _)))).symm)
  · refine (congrArg (fun l : List (Held ℕ) => (l[i]?.map (Held.play · (coins i).tosses)).bind (Play.part · position)) (C.held_linked L first blank V trees n first w string coins (r, fresh))).trans ?_
    have key (R : System p) (P V w t c answer s) (x : Held ℕ) (y : R.accepts) (e : x.attempts = tries R P V w c t) (a : x.anchor.1 = KL.given) (b : x.sealed.1 = dom)
        (d : (x.sealed.2.2 0).2 = digestBytes c.root ++ digestBytes c.point ++ answer) : ((markHeld (Held.salted x s)).play c.tosses).part position = none :=
      have d : Iop.Proof.Dressed R.schemeLayout c x ⟨Iop.Proof.bareWord x.anchor, fun n => Iop.Proof.bareWord (x.copy n), x.copies, answer, R.attemptOnce P V false w t false (digestBytes c.point)⟩ :=
        ⟨rfl, fun _ => rfl, rfl, b, d, ⟨_, by rw [e]; rfl, .self⟩, fun k => absurd (k.trans a) (show dom ≠ KL.given by decide),
          (R.once_follows P V y w t false _).avoids ⟨List.mem_cons_self, show dom ∉ [KL.given] by decide⟩, fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj⟩
      (congrFun (Held.play_salted x s c.tosses).leaves.1 position).trans ((congrFun (Iop.Proof.leaves_alike (d.play _)).1 position).trans (part_salted R _ _ _ _))
    rcases i with _ | _ | i
    exacts [key (Spun.atLink C.S).model _ _ _ _ _ _ _ _ (sides yes').1 rfl rfl rfl rfl, key ((Spun.atLink C.S).at string).safe _ _ _ _ _ _ _ _ (sides yes').2 rfl rfl rfl rfl, rfl]
end Troupe
end KL
