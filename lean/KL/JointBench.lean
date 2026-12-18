-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointBench.lean: a judge's provider as a troupe of one program, which may stand on a common master. -/
import KL.FinalJudgeKeys
import KL.FinalKits
noncomputable section
namespace KL.Final.Judge
open KL.Klv KL.Bridge KL.Cards.Rooms FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
/-- A view with one mode, under the name that a judge gives it. -/
def plainView {Mode : Type} (view : ServiceView (Ride.Linked Mode ℕ)) : ServiceView interfaceWithLinks := { view with batches := view.batches.map fun shown => (shown.1.map fun _ => (), shown.2) }
variable {judge : Judge} (provider : judge.Provider) {budget : LinkBudget}
namespace Provider
def troupe : Troupe p128 Unit := ⟨⟨judge.kernel, fun _ => judge.kernel.shift⟩, provider.planned, provider.tables, fun _ => provider.planned, fun s m => provider.tables.batch s m.2, fun m => provider.tables.verdict m.2, 0⟩
abbrev links := provider.plans.links judge.schedules.pair
/-- Its provers are the provider's, with salts for more trees. -/
theorem troupe_eq (blank trees) : let A := provider.troupe.node provider.links ⟨(), ()⟩ blank trees budget; let S := judge.kernel
    let honest := S.dressed provider.planned provider.tables () trees; let later := S.later provider.planned provider.tables provider.links () trees
    A.protocol ⟨(), ()⟩ = S.firstAt provider.planned () ∧ A.honest.sample = honest.sample ∧ A.honest.committers ⟨(), ()⟩ = honest.committers () ∧ A.honest.strategy ⟨(), ()⟩ = honest.strategy () ∧
    A.later.provers ⟨(), ()⟩ = later.provers () ∧ A.later.strategy ⟨(), ()⟩ = later.strategy () := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem met (x m l) (few : l.length ≤ judge.schedules.slots) : provider.troupe.Met x m l := fun s => provider.meets.2.2 s x () l (.inl (by rw [provider.admits]; exact few))
theorem work (i) : let C := provider.troupe; 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53 :=
  have cost {S : Pair} (h : S.batchEffort ≤ 4 * 2 ^ 51) : 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 ≤ 2 ^ 53 := le_trans (by unfold Pair.batchEffort; omega) h
  cost (Proof.planned provider).2.2.2
set_option maxHeartbeats 800000 in
theorem steady (renews : provider.Renews budget) : let C := provider.troupe
    (C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink provider.links fun _ => provider.links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) ∧
    provider.links.passes C.S.toPair C.H ∧ C.S.toPair.sizes.start ≤ 2 ^ 48 ∧ (Spun.atLink C.S).toPair.sizes.start ≤ 2 ^ 48 := by
  intro C; have k := (Bool.and_eq_true_iff.1 provider.accepted).1; have h := provider.meets
  have own i : C.room i = judge.kernel := rfl
  have c i : (C.room i).passes ∧ (C.room i).Settled ∧ (C.room i).Rights := own i ▸ (Proof.planned provider).1
  have firm i s : ((C.room i).at s).Firm := ⟨(c i).1, ((c i).2.1 s).1, ((c i).2.1 s).2, (c i).2.2.1 s⟩
  have same i : (C.room i).toPair = judge.schedules.pair := congrArg (·.toPair) (own i)
  have gen i : (C.room i).gen = judge.schedules.kinds.gen p128 := congrArg (·.gen) (own i)
  have p i := honest_plain (S := C.room i) k (same i) rfl (gen i)
  have q i := (links_plain (S := C.room i) k renews.1 (same i) rfl (gen i) (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0).1
  have wide := (of_decide_eq_true (Bool.and_eq_true_iff.1 renews.1).2).2.2
  rw [← same ()] at wide
  have sizes := (of_decide_eq_true (Bool.and_eq_true_iff.1 k).2).1.1
  have most i := (p i).2.2.2.2.2.2.trans (show tier judge.schedules.pair ≤ 2 ^ 51 by unfold tier; split <;> norm_num)
  have some := Spun.some_rule (S := C.S) (p ()).1.1 h
  have total := Spun.atLink_meets (S := C.S) (L := provider.links) h
  have fit i : (C.plans i).fit C.H = provider.planned := rfl
  have r : C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) := by
    refine ⟨fun s x => ⟨⟨firm () s, _, _, ⟨(p ()).1.1, (p ()).1.2.1, (p ()).1.2.2.1, ⟨h.1, h.2.1 s⟩, (p ()).1.2.2.2⟩, (p ()).2.1⟩, fun i => firm i s, fun i => ?_, (p ()).2.2.2.1, fun i => ?_⟩, fun i => (c i).2.2.2⟩ <;>
      rw [show (C.crew s x).plan i = _ from fit i]
    · exact ⟨(p i).1.1, (p i).1.2.2.1, _, _, (p i).1.2.1, (p i).1.2.2.2, (p i).2.1⟩
    · exact ⟨⟨⟨sizes, (p i).2.2.2.2.1⟩, (p i).2.2.2.1, Nat.zero_le _⟩, most i, (p i).2.2.1, le_rfl⟩
  have firm' (i s) : ((Spun.atLink (C.room i)).at s).Firm := have a := Spun.atLink_settled (c i).2.1 s
    ⟨Pair.atLink_passes (c i).1 fun g => by cases g; exacts [some false, some true], a.1, a.2, (c i).2.2.1 s⟩
  have r' : (C.atLink provider.links fun _ => provider.links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) := by
    refine ⟨fun s x => ⟨⟨firm' () s, _, _, ⟨(of_decide_eq_true (q ()).2.1).1, (q ()).2.2.1, (q ()).2.2.2.1, ⟨total.1, total.2.1 s⟩, (p ()).1.2.2.2⟩, (q ()).2.2.2.2.2⟩, fun i => firm' i s, fun i => ?_, wide.1, fun i => ?_⟩, fun i => (c i).2.2.2⟩ <;>
      rw [show ((C.atLink provider.links fun _ => provider.links).crew s x).plan i = _ from congrArg (PairPlans.atLink (C.room i).toPair · provider.links) (fit i)]
    · exact ⟨(of_decide_eq_true (q i).2.1).1, (q i).2.2.2.1, _, _, (q i).2.2.1, (p i).1.2.2.2, (q i).2.2.2.2.2⟩
    · exact ⟨⟨⟨sizes, (p i).2.2.2.2.1⟩, wide.1, Nat.zero_le _⟩, most i, (guess_atLink («S» := C.room i)).trans_le (p i).2.2.1, le_rfl⟩
  exact ⟨⟨r, r'⟩, (q ()).2.1, (p ()).2.2.2.2.2.1, wide.2⟩
theorem tells_eq (blank trees x m l) : PMF.pure ((provider.troupe.node provider.links ⟨(), ()⟩ blank trees budget).tells x ⟨m, l⟩) = leakWithLinks (leakWithBits x.2 x.1) ⟨m.map fun _ => (), l⟩ := by
  rw [← Proof.tells_eq provider]; cases m; exacts [rfl, Eq.symm (PMF.pure_map ..)]
/-- After Judge.Proof.servedLinked. -/
theorem served {blank trees x hash} {view : ServiceView (Ride.Linked provider.troupe.Mode ℕ)} (k : provider.troupe.Shows provider.links ⟨(), ()⟩ blank (fun _ => True) trees x budget (endRule.on hash) view) :
    ServedWithLinks budget x.2 x.1 hash (plainView view) := by
  obtain ⟨w, s⟩ := x
  obtain ⟨first, m, ⟨⟨r, a⟩, a'⟩, b, c, d⟩ := k; obtain ⟨r', a'⟩ := a' _ rfl
  have u₁ : (plainView view).turns = view.turns := List.map_map.trans (List.map_congr_left (by rintro ⟨_, _ | _ | _, _⟩ - <;> rfl))
  have u₂ : (plainView view).withoutLinks.batches = view.withoutLinks.batches.map fun y => ((), y.2) := by
    simp only [ServiceView.withoutLinks, plainView, List.filterMap_map, List.map_filterMap]
    congr 1; funext ⟨m, x, l⟩; rcases m with _ | _ <;> rcases x with _ | _ | _ <;> rfl
  have u₃ : (plainView view).linkBefore = view.linkBefore := by funext; simp only [ServiceView.linkBefore, ServiceView.links, plainView, ← List.map_take, List.filterMap_map, Function.comp_def]
  have u₄ : (plainView view).withoutLinks.parts = view.withoutLinks.parts := by simp only [ServiceView.withoutLinks, u₁]; rfl
  refine ⟨first, m, ⟨⟨r, a.trans (evaluate_underRule ..).symm⟩, r', a'.trans (evaluate_underRule ..).symm⟩, fun t x e => ?_, fun t f own more e => ?_, fun i file packages e => ?_⟩
  · obtain ⟨⟨y, z⟩, e', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
    have := b t _ e'; rw [u₁]; cases y <;> exact this
  · obtain ⟨⟨_ | y, z⟩, e', ⟨⟩⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
    exact u₃ ▸ c t y f _ _ e'
  rw [u₂] at e; rw [u₄]
  obtain ⟨⟨y, z⟩, e', ⟨⟩⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
  obtain ⟨⟨_, evidence, reports⟩, ⟨rfl, empty, same, v, read, all⟩, parts⟩ := d i _ e'
  dsimp only at *
  have held (client) : let x := besideSetup (first.weights, first.safeguardWeights) { file.1 with client }; let y := besideSetup (first.weights, first.safeguardWeights) file.1
      ({ x.1 with client := [] }, x.2) = y ∧ x.1.client = client ∧ x.1.safeguardCommitment = first.safeguardCommitment := by
    unfold besideSetup; rw [← empty, ← same]; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  have reads (slot) (lt : slot < judge.schedules.slots) : readings judge hash (view.commitment, first.safeguardCommitment) ((), besideSetup (first.weights, first.safeguardWeights) file.1) evidence slot = some ((), v slot) := by
    rw [(Judge.Proof.linked_at judge hash _ [] [] _ evidence).2]; dsimp only
    have := congrArg Prod.fst (held file.1.client).1; dsimp only at this; erw [this, read]
    refine congrArg (Option.map _) (show List.lookup slot ((List.range judge.schedules.slots).map _) = some _ from ?_)
    have := List.mem_range.2 lt; clear * - this; revert this; induction List.range _ <;> simp_all [List.lookup_cons]; rename_i ih; rintro (rfl | h); simp; split <;> simp_all
  refine ⟨evidence, reports, parts, fun slot lt => by erw [reads slot lt]; rfl, fun member slot own m => ?_⟩
  have g := all _ slot own m
  split <;> rename_i fit <;> rw [← Proof.relation_iff judge w] at fit; swap; · erw [if_neg fit] at g; exact g
  erw [if_pos fit] at g; obtain ⟨⟨lt, -⟩, isRight, client, o, n, yes⟩ := g
  refine ⟨client, o, (Judge.Proof.linked_at judge hash _ _ _ _ []).1.trans (decide_eq_true ⟨congrArg Option.isSome yes, (held client).2.2⟩), ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨congrArg ((), ·) ((held client).1.trans (held file.1.client).1.symm), ((), v slot), ?_, Judge.Proof.right judge w s _ _ ((), v slot) isRight⟩
  exact (congrArg _ ((congrArg (fun l : Bytes => number ((l.drop 1).take 4)) (held client).2.1).trans n)).trans (reads slot lt)
end Provider
end KL.Final.Judge
