-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardTwoZk.lean: lemmas on hiding for several programs at one string. -/
import KL.GuardTwo
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Crew
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted CodeToy.Argument Compiler.Proof _root_.KL.Guarded
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {I : Type} {C : Crew p I} {w b n : ℕ} {g ε : ℝ≥0∞} (r : C.Steady w b n g ε)
  (first : C.Mode) (blank : C.S.Secrets) {Valid : C.S.Secrets → Prop} {admits : C.Mode → List ClientRequest → Prop}
theorem ruled_at {S : BitCheckedProofService} {s x change} (a : HoldsInEveryRun (S.service s x) S.limits fun hash view => SearchesFind hash → S.ServesClients s x hash (view.onRequests change))
    (a' : HoldsInEveryRun (S.service s x) S.limits fun hash view => SearchesFind hash → S.ServesBits s x hash (view.onRequests change)) :
    HoldsInEveryRun ((ruledBitCheck S).service s x) S.limits fun hash view => (ruledBitCheck S).ServesClients s x hash (view.onRequests change) ∧ (ruledBitCheck S).ServesBits s x hash (view.onRequests change) := fun run hash view seen => by
  have u := Compiler.Proof.underRule_of_found a (fun _ _ _ => id) run hash view seen
  have v := Compiler.Proof.underRule_of_found a' (fun _ _ _ => id) run hash view seen
  refine ⟨by simpa only [ProofSystem.ServesClients, evaluate_underRule] using u, ?_⟩
  simp only [BitCheckedProofSystem.ServesBits, BitCheckedProofSystem.bitCheck, evaluate_underRule] at v ⊢
  exact v
include r
theorem Steady.once : C.S.model.Total (C.S.plansOf C.H false) C.W.model ∧ C.S.safe.Total (C.S.plansOf C.H true) C.W.safe := let ⟨_, _, h, _⟩ := r.base.2; h.once
theorem Steady.sides : (C.S.plansOf C.H false).accepts C.S.model.toPrograms ∧ (C.S.plansOf C.H true).accepts C.S.safe.toPrograms := let ⟨_, _, h, _⟩ := r.base.2; planSides h.plans
theorem Steady.branch (i) (x : C.S.model.Weights) : (C.wit i).model.branch x < (C.at i).batch.rules.length := branch_lt (W := C.wit i) (r.plans i).1 (r.once.1 x).1
theorem Steady.view (before : Iop.Before (C.kinds (C.S.Both C.H)) C.S.Secrets) (tosses : Tosses) : let honest := (C.customs first blank Valid).honest; let m := before.batch.mode; let S := C.at m.1; let H := C.plan m.1
    let shown := (honest.offline m before.secrets before.string before.coins before.randomness).zipIdx.map fun (one, i) => one.at fun _ => S.openedOf tosses (if i = 0 then given else guardWord)
    ∃ seeds : C.S.Reel C.H → Tape p H.view.items.length H.size, (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧ ∀ t, (honest.play before t tosses).kept →
      let σ := S.fitted H.view tosses (S.seenBoth m.2 ((shown.map (·.data 1)).getD 0 ([], [])).1 ((shown.map (·.data 1)).getD 1 ([], [])).1)
        (fun f => (shown.map (·.table 1)).getD (if f = given then 0 else 1) fun _ => []) (seeds t)
      (honest.play before t tosses).moves = movesOf σ (S.online false) ∧ (honest.play before t tosses).result = (false, σ, (S.toss true tosses).coins) ∧
      S.Served H (C.wit m.1) m.2 before.secrets t (before.batch.members.map fun member => (member.1.prompt, member.1.output)) (false, σ, (S.toss true tosses).coins) := by
  intro honest m S H shown
  have fixed := (of_decide_eq_true (r.plans m.1).1).2.2.2.2.2.1
  obtain ⟨seeds, even, core⟩ := both_view (W := C.wit m.1) (r.each m.1).passes (r.plans m.1).1 (x := before.secrets) (r.branch m.1 _) tosses m.2 before.randomness (before.batch.members.map fun member => (member.1.prompt, member.1.output))
    ((shown.map (·.data 1)).getD 0 ([], [])).1 ((shown.map (·.data 1)).getD 1 ([], [])).1 (fun f => (shown.map (·.table 1)).getD (if f = given then 0 else 1) fun _ => [])
    (fun _ _ => ∅) (fun _ _ _ _ hi => of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true fixed).2.2 _ hi))
    (by exact List.forall_mem_cons.2 ⟨fun place mem lt => (if_pos mem).trans (if_pos (And.intro le_rfl lt)),
      List.forall_mem_singleton.2 fun place mem lt => (if_pos mem).trans (if_pos (And.intro le_rfl lt))⟩)
  refine ⟨seeds, even, fun t kept => ?_⟩
  intro σ
  obtain ⟨σ', c, moves, result, served, -⟩ := core t kept
  have e : σ = _ := fitted_eq fixed c
  rw [result] at served
  rw [e]
  exact ⟨moves, result, served⟩
theorem Steady.shut (before : Iop.Before (C.kinds (C.S.Both C.H)) C.S.Secrets) (tosses : Tosses) {k} (away : (C.at before.batch.mode.1).Away) (shut : (C.plan before.batch.mode.1).shut (C.at before.batch.mode.1).toPair k) :
    let honest := (C.customs first blank Valid).honest
    Unguessable (honest.tape before.batch.mode) (fun tape => (honest.play before tape tosses).kept) (honest.view before · tosses)
      (fun tape => (honest.play before tape tosses).part ((C.at before.batch.mode.1).batchLayout false)) (fun tape => (honest.play before tape tosses).Opens) (1 / p ^ k) := by
  intro honest
  let m := before.batch.mode; let S := C.at m.1; let H := C.plan m.1
  refine System.veiled_shut (S := S.toSystem) shut fun a a' => ?_
  let index i := (((honest.offline m before.secrets before.string before.coins before.randomness).map (·.data 1)).getD i ([], [])).1
  let table (f : ℕ) : ℕ → Bytes := ((S.copies H before.secrets before.randomness).getD (if f = given then 0 else 1) (0, ⟨0, 0⟩, fun _ => [])).2.2
  let seen := S.seenBoth m.2 (index 0) (index 1)
  have fixed' := (of_decide_eq_true (r.plans m.1).1).2.2.2.2.2.1
  obtain ⟨seeds, even, core⟩ := both_view (W := C.wit m.1) (r.each m.1).passes (r.plans m.1).1 (x := before.secrets) (r.branch m.1 _) tosses m.2 before.randomness
    (before.batch.members.map fun member => (member.1.prompt, member.1.output)) (index 0) (index 1) table
    (fun item _ => if H.roomy S.toPrograms item then {a, a'} else ∅) (fun f lo cnt T hi => by
      split
      next h => exact (Nat.add_le_add_left card_le_two _).trans (of_decide_eq_true h).1
      exact of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true fixed').2.2 _ hi)) (by exact List.forall_mem_cons.2 ⟨fun _ _ _ => rfl, List.forall_mem_singleton.2 fun _ _ _ => rfl⟩)
  refine ⟨seeds, even, S.pub true tosses seen, fun s => let σ := S.fitted H.view tosses seen table s
    (1, ([0, 0], movesOf σ (S.online false), false, σ, (S.toss true tosses).coins), honest.told before 0), fun s s' fits => ?_, fun t kept => ?_⟩
  · beta_reduce
    rw [fitted, fitted, show S.Fitting H.view tosses seen table s = S.Fitting H.view tosses seen table s' from funext fun σ => propext
      ⟨fun c => { c with items := fun j item e => (fits j item σ e).1 (c.items j item e) }, fun c => { c with items := fun j item e => (fits j item σ e).2 (c.items j item e) }⟩]
  obtain ⟨σ, c, moves, result, -, pub, sent, spare⟩ := core t kept
  refine ⟨?_, System.veiled (S := S.toSystem) shut away seen (play_sent _ _ _ _ _ rfl) moves pub sent spare⟩
  beta_reduce
  rw [show S.fitted H.view tosses _ _ _ = _ from fitted_eq fixed' c]
  exact congrArg₂ (fun m r => (1, (([0, 0] : Bytes), m, r), honest.told before 0)) moves result
abbrev laidAll (C : Crew p I) := Iop.FamilyLayout.at (T := C.kinds (C.S.Both C.H)) C.family C.laid
theorem Steady.noGuess : (C.customs first blank Valid).honest.LeavesUnguessable C.laidAll admits g := by
  refine ⟨fun _ _ _ _ => unguessable_none fun _ (i, _) => Option.bind_eq_none_iff.2 fun _ _ => by split <;> exact Option.bind_eq_none_iff.2 fun _ _ => rfl, fun before tosses _ => ?_⟩
  let honest := (C.customs first blank Valid).honest; let S := C.at before.batch.mode.1; let H := C.plan before.batch.mode.1
  suffices h : Unguessable (honest.tape before.batch.mode) (fun tape => (honest.play before tape tosses).kept) (honest.view before · tosses)
      (fun tape => (honest.play before tape tosses).part (S.batchLayout false)) (fun tape => (honest.play before tape tosses).Opens) (S.guess H) from
    have le := (r.small.2 before.batch.mode.1).2.2.1; ⟨fun a b => (h.1 a b).trans le, fun a b c => (h.2 a b c).trans le, fun a b => (h.3 a b).trans le⟩
  have one (E) : eventProbability (honest.tape before.batch.mode) E ≤ 1 :=
    ((PMF.toOuterMeasure _).mono (Set.subset_univ E)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))
  unfold Guarded.guess
  split_ifs with salted away
  · have none (tape x) : (honest.play before tape tosses).part (S.batchLayout false) x = none := Option.eq_none_iff_forall_ne_some.2 fun _ h => by
      obtain ⟨-, -, -, low, -⟩ := S.toSystem.part_eq h
      simp [Programs.parts, salted] at low
    constructor <;> intros <;> simp [none, eventProbability]
  · by_cases e : H.hidden S.toPair = 0
    · rw [e, pow_zero, div_one]; exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
    · exact r.shut first blank before tosses away (Nat.findGreatest_of_ne_zero rfl e)
  · exact ⟨fun _ _ => one _, fun _ _ _ => one _, fun _ _ => one _⟩
abbrev clad (C : Crew p I) (first blank Valid) := (C.customs first blank Valid).honest.dress C.laidAll (C.even first blank Valid)
theorem Steady.slots (i) : (C.at i).slots < 2 ^ 32 := (of_decide_eq_true (r.each i).passes).2.1
theorem Steady.cladSmall : (C.clad first blank Valid).Small admits (C.sizes w b n) where
  draws := ⟨fun _ => trivial, fun _ _ => trivial⟩
  oneRelease _ _ _ := rfl
  slots m := (r.small.2 m.1).1.1
  offline x string coins _ drawn _ := by
    have yes := Guarded.sides r.base.1.passes
    refine ⟨FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (a := C.S.toPair.sizes.start) (P := Any)
      (Counted.step (a := 0) (P := (· = [])) (done rfl) ?_ (Nat.zero_le _)) (fun _ _ => done trivial) le_rfl),
      List.forall_mem_cons.2 ⟨C.S.model.named_small _ _ given _ _ _ yes.1 _ _ _ _ (C.S.lengths.1.trans r.small.1),
        List.forall_mem_singleton.2 (C.S.safe.named_small _ _ guardWord _ _ _ yes.2 _ _ _ _ (C.S.lengths.2.1.trans r.small.1))⟩⟩
    rintro _ rfl
    exact Counted.step (C.S.model.named_release _ _ given _ _ _ yes.1 _ _) (fun _ _ => Counted.step (C.S.safe.named_release _ _ guardWord _ _ _ yes.2 _ _)
      (fun _ _ => done trivial) (Nat.le_sub_of_add_le' (Nat.le_add_right _ _))) (le_add_right (Nat.le_add_right _ _))
  online before _ tape _ := by
    let m := before.batch.mode; let S := C.at m.1; have yes := (r.each m.1).passes
    have follows index index' := S.both_follows (C.plan m.1) (C.wit m.1) yes m.2 before.secrets before.randomness tape
      (before.batch.members.map fun member => (member.1.prompt, member.1.output)) index index' false
    refine ⟨⟨rfl, (follows _ _).regular' (fun j => (S.work_le _ j).1) (S.trees_begin yes rfl rfl), fun tosses => ?_⟩,
      fun _ _ => FewAlg.queryBound (few_le (few_first ((follows _ _).runs' fun x => by rw [Nat.zero_add]; rfl) _ _ _) (r.small.2 m.1).2.1)⟩
    have index := fun index index' => (follows index index').play' (cards := (S.cards.getD · 0)) (work := (S.batchLayout false).work) tosses
    have le : spokenIn (S.online false) ≤ w := S.lengths.2.2.trans (r.small.2 m.1).1.2.1
    refine ⟨(index ..).1.trans ?_, (states_le _ _).trans ((Nat.mul_le_mul_left 2 (index ..).1).trans ?_), (index ..).2.trans ?_⟩
    exacts [show 0 + _ ≤ 2 * w + 1 by omega, show 2 * (0 + _) ≤ 4 * w + 2 by omega, show 0 + _ ≤ w by omega]
theorem Steady.cladWithin {trees} (wide : w + n + 2 ≤ trees) : (C.clad first blank Valid).Within trees (2 ^ 35) :=
  have le : w ≤ trees := by omega
  have a := (Guarded.sides r.base.1.passes).1; have b := (Guarded.sides r.base.1.passes).2
  { two := ⟨by omega, by norm_num⟩
    offline := fun _ _ _ _ => List.forall_mem_cons.2 ⟨⟨(C.S.model.sizes a).1, fun _ => (C.S.model.sizes a true).1, show 1 < trees by omega, _,
      shapes_fit ((C.S.lengths.1.trans r.small.1).trans le) (Programs.runs a false).1, (C.S.model.once_follows _ _ a _ _ false _).sends⟩,
      List.forall_mem_singleton.2 ⟨(C.S.safe.sizes b).1, fun _ => (C.S.safe.sizes b true).1, show 1 < trees by omega, _,
        shapes_fit ((C.S.lengths.2.1.trans r.small.1).trans le) (Programs.runs b false).1, (C.S.safe.once_follows _ _ b _ _ false _).sends⟩⟩
    online := fun m x drawn tape texts => ⟨(r.small.2 m.1).1.1.2.trans (by omega), _,
      shapes_fit' (((C.at m.1).lengths.2.2.trans (r.small.2 m.1).1.2.1).trans le) (Option.isSome_of_eq_some (Pair.ran (r.each m.1).passes false).1),
      fun _ _ _ => ((C.at m.1).both_follows (C.plan m.1) (C.wit m.1) (r.each m.1).passes m.2 x drawn tape texts _ _ false).sends'⟩ }
theorem Steady.setApart : (C.customs first blank Valid).honest.Apart C.laidAll :=
  have distinct (tree work marked) : Iop.Layout.Distinct ⟨tree, work, fun _ => some .place, marked⟩ := fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj
  have yes := Guarded.sides r.base.1.passes
  ⟨fun _ => ⟨rfl, .nil⟩, fun _ => ⟨distinct _ _ _, distinct _ _ _, fun _ => distinct _ _ _⟩, fun _ => ⟨show dom ≠ given by decide, by rintro _ ⟨⟩; exact show dom ≠ given by decide⟩,
    fun _ _ _ _ _ => List.forall_mem_cons.2 ⟨(C.S.model.once_follows _ _ yes.1 _ _ false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩,
      List.forall_mem_singleton.2 ((C.S.safe.once_follows _ _ yes.2 _ _ false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩)⟩⟩
end KL.Crew
