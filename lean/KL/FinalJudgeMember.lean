-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJudgeMember.lean: each member of a judge's model block, and each prompt and question, can be committed. -/
import KL.FinalWholeSpec
import KL.FinalJudgeServe
import KL.FinalMember
import KL.BlockOnto
import KL.ReadAlike
namespace KL.Blocks
open Finset
theorem Sizes.tokens_lawful {Z : Sizes} {steps} (num : ℕ → ℕ) (low : ∀ n, num n ≤ 2 ^ 20) (one : Z.many = 1) (tokens : ∀ n < 3 + Z.question + Z.prompt, 2 ≤ n → n ≠ 2 + Z.question → num n < Z.vocabulary) (first : ∀ s ∈ Z.start, num (3 + Z.question) = s) :
    ∃ x, Z.Lawful {} [] steps x ∧ ∀ n, Z.figure x n = num n := by
  let limb (u : ℤ) (i : ℕ) : ℤ := if i = 0 then (u + 32896) % 65536 - 32896 else if i = 1 then (u + 32896) / 65536 else 0
  let x : Values := ⟨fun i j c => if i = Z.lines ∧ j = 0 then limb (num (c / 5)) (c % 5) else 0, fun _ _ _ => 0⟩
  have f n : Z.figure x n = num n := by
    rw [Sizes.figure, sum_congr rfl fun i m => by have := mem_range.1 m; simp only [x, and_self, if_true, show (5 * n + i) / 5 = n by omega, show (5 * n + i) % 5 = i by omega]; rfl]
    simp [limb, sum_range_succ]; omega
  refine ⟨x, ⟨⟨fun i _ j _ c _ => ?_, fun _ _ _ _ _ _ => ?_, fun n m => ?_⟩, fun _ _ => ⟨nofun, nofun, nofun⟩, nofun, nofun⟩, f⟩
  · have := low (c / 5); simp only [x, limb]; split_ifs <;> omega
  · simp only [x, Sizes.sunk]; split <;> omega
  rw [f]; unfold Sizes.numbers at m; unfold Sizes.kind
  refine ⟨fun k => ⟨by omega, Int.ofNat_lt.2 (tokens n (by omega) ?_ ?_)⟩, fun k s e => congrArg _ (.trans (congrArg num ?_) (first s e))⟩ <;> split_ifs at k <;> omega
end KL.Blocks
namespace KL.Eval
/-- Equivalent runs give one bit. -/
theorem JudgeModelValues.bit_congr {A : JudgeModelValues} {J model R R' other} {r : Request} (h : Run.Equivalent R R') (member : A.IsMember J model) (ends : R.vocab = model.vocab ∧ R.context = model.context) (some : r.text ≠ []) :
    A.bit J R other r = A.bit J R' other r := by
  suffices ∀ x ≠ [], ((∃ u ∈ x, R.vocab ≤ u) ∨ J.max_input < (A.prompt ++ x ++ A.question).length ∨ R.greedy (A.prompt ++ x ++ A.question) ≠ J.expect ↔
      (∃ u ∈ x, R'.vocab ≤ u) ∨ J.max_input < (A.prompt ++ x ++ A.question).length ∨ R'.greedy (A.prompt ++ x ++ A.question) ≠ J.expect) from decide_eq_decide.2 (this _ (by split; exacts [nofun, some]))
  intro x pos; rw [← h.sizes.1]; refine or_congr_right' fun a => or_congr_right' fun b => ?_
  have takes : R.Takes (A.prompt ++ x ++ A.question) := by
    refine ⟨by have := List.length_pos_iff.2 pos; simp only [List.length_append]; omega, (not_lt.1 b).trans (ends.2 ▸ member.2.2.2.2.2), fun u m => ?_⟩
    simp only [List.mem_append] at m; obtain (m | m) | m := m
    exacts [ends.1 ▸ member.2.2.1 u (List.mem_append_left _ m), not_le.1 fun k => a ⟨u, m, k⟩, ends.1 ▸ member.2.2.1 u (List.mem_append_right _ m)]
  rw [h.answer takes]
end KL.Eval
namespace KL.Final.Judge
open KL.Klv KL.Bridge KL.Ends KL.Spec KL.Blocks
open Dsl (Inputs)
variable {judge : Judge} {x : Inputs} (tie : x.Judges judge.schedules judge.layout judge.statement) {plans} (planned : judge.Planned plans)
include tie planned
theorem Proof.members (M) (member : Eval.IsMember x.read M) : ∃ w : judge.Weights, ∃ N ∈ x.read.opened (judge.tensors w), (Eval.eval x.read N).Equivalent (Eval.eval x.read M) := by
  have ok := planned; have k := (Says.Judging.parts judge.accepted).2.2
  simp only [Planned, Says.Judging.planned, Says.Judging.back, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at ok
  obtain ⟨-, -, ⟨⟨⟨⟨⟨⟨served, r⟩, fits⟩, -⟩, -⟩, -⟩, -⟩, blank⟩ := ok
  simp only [Says.Judging.allFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at k
  have formed : Bridge.Formed judge.schedules judge.layout := flat_format (Says.Further.full judge.schedules.unfed) _ k.1.1.1 ⟨served, r, fun q m => (fits q m).1⟩
  obtain ⟨Z, z⟩ : ∃ Z, judge.layout.lineup = .ten Z := by have := k.1.1.2.1.1; revert this; cases judge.layout.lineup <;> rintro ⟨⟩; exact ⟨_, rfl⟩
  have room : pairOnto judge.schedules judge.layout = [] := by have := List.isEmpty_iff.1 tie.holds; rwa [Cards.memberFaults, z] at this
  obtain ⟨y, -⟩ := pair_blank _ _ blank 0 Lineup.length_members.1
  obtain ⟨P, first⟩ : ∃ P, P ∈ (pair judge.schedules judge.layout)[0]? := ⟨_, List.getElem?_eq_getElem Lineup.length_members.1⟩
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 tie.walked.1; obtain ⟨U, walk, key, -⟩ := Dsl.Spec.derives_ok (Dsl.ok_of h)
  have ten : U.core matches .ten _ := by rw [← key, z]; simp [Lineup.bare, Lineup.core]
  obtain ⟨model, one, -, ⟨-, S, walked, rfl⟩ | ⟨-, k⟩⟩ | k := Dsl.Spec.walk_ok walk; rotate_left
  · obtain ⟨F, -, rfl⟩ := Dsl.Model.floats_ok k; revert ten; unfold Dsl.Floats.lineup; dsimp only; cases F.long <;> cases F.mix <;> simp [Lineup.core]
  · obtain ⟨_, _, _, rfl, -⟩ := Dsl.Spec.framed_ok k; cases ten
  obtain ⟨s, lie, all⟩ := Eval.Transformer.lays_ten (by rw [z]) one walked key served P (List.mem_of_getElem? first)
  obtain ⟨w, ⟨small, f, hold⟩, runs⟩ := all M member
  obtain ⟨v, e, -, agree⟩ := pair_onto _ _ formed room y first small f
  have within : withinAxes (judge.layout.laid.getD 0 []) P.branch.once (setsOf judge.schedules judge.layout) := by
    have := List.flatten_eq_nil_iff.1 room _ (List.mem_mapIdx.2 ⟨0, Lineup.length_members.1, rfl⟩)
    exact (List.getElem?_eq_some_iff.1 first).2 ▸ (of_decide_eq_true (KL.Even.need_nil.1 (List.append_eq_nil_iff.1 this).1)).1.1
  have same := Shapes.same (lie _ _ within) agree
  have twins : Twins (judge.layout.at .weight v.1.1 v.1.1) w := by rw [Layout.at, e] at same agree ⊢; exact Shapes.twins hold same agree.proper
  obtain ⟨N, o, c⟩ := runs _ twins
  exact ⟨v.1, _, by rw [Dsl.Spec.opened_ten one walk]; exact congrArg (Option.map _) o, c⟩
theorem Proof.values {name own} (found : Says.Judging.found judge.part = some (name, own)) (A : Eval.JudgeModelValues) (member : A.IsMember own x.read) (w : judge.Weights) : ∃ s : judge.Safeguard, judge.asks w s = A := by
  obtain ⟨Z, z, -, first, pos, terms⟩ := Proof.ten judge w; obtain ⟨s₁, s₂, -, -, s₅⟩ := Proof.settings found; have named := (Proof.named judge).1
  obtain ⟨few, st, r⟩ := Says.Judging.parts judge.accepted; have c := (Says.Judging.checked judge.accepted).1; have ok := planned
  simp only [Planned, Says.Judging.planned, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok; obtain ⟨-, -, b, -⟩ := ok
  simp only [Says.Judging.allFaults, Says.Judging.guardSide, sideFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at r
  obtain ⟨-, ⟨each, side, -⟩, -⟩ := r
  have reads : Blocks.Reads (judge.settings.up judge.schedules.unfed) judge.layout := reads_ok tie.readable
  obtain ⟨B, e, sizes, room, view⟩ := seen reads; have fk := (each B (e ▸ .head _)).1; have ends := side _ (List.mem_map_of_mem (e ▸ .head _ : B ∈ _))
  obtain ⟨holds, pitch, -⟩ := blank_gives (List.append_eq_nil_iff.1 b).2 e (absurd rfl)
  obtain ⟨P, e'⟩ : ∃ P, pair judge.schedules judge.layout = [P] := by simp only [pair, pairAt, Bridge.Setup.members, z]; exact ⟨_, rfl⟩
  have many : P.ends.many = 1 := ((of_decide_eq_true st).2.2.2 P (e' ▸ .head _)).2.1; replace terms := terms P (e' ▸ .head _)
  have same : (B.ends.many = P.ends.many ∧ B.ends.question = P.ends.question ∧ B.ends.vocabulary = P.ends.vocabulary ∧ B.ends.start = P.ends.start) ∧ B.ends.prompted = some judge.settings.length ∧ B.ends.figure = P.ends.figure := by
    simp only [pair, pairAt, Bridge.Setup.members, z] at e e'; cases e; cases e'; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  have q : P.ends.question = A.question.length := (congrArg (·.question) terms).trans (named.1.trans (s₂.trans member.2.1.symm))
  have n : judge.settings.length = A.prompt.length := s₁.trans member.1.symm
  have voc : P.ends.vocabulary = x.read.vocab := (congrArg (·.vocabulary) terms).trans tie.seated.2.1
  have small : x.read.vocab ≤ 2 ^ 20 := voc ▸ same.1.2.2.1 ▸ Allow.GuardRules.small_vocabulary ends.1
  let num k := if k < 3 + A.question.length then A.question.getD (k - 2) 0 else A.prompt.getD (k - (3 + A.question.length)) 0
  have got {l : List ℕ} (h : ∀ u ∈ l, u < x.read.vocab) (i) : l.getD i 0 ≤ x.read.vocab ∧ (i < l.length → l.getD i 0 < x.read.vocab) := by
    by_cases c : i < l.length; exacts [by rw [List.getD_eq_getElem _ _ c]; exact ⟨(h _ (List.getElem_mem c)).le, fun _ => h _ (List.getElem_mem c)⟩, ⟨List.getD_eq_default _ _ (not_lt.1 c) ▸ Nat.zero_le _, (absurd · c)⟩]
  obtain ⟨hp, hq⟩ := List.forall_mem_append.1 member.2.2.1
  obtain ⟨y, law, figure⟩ := Sizes.tokens_lawful (Z := (tableOf (judge.settings.up judge.schedules.unfed) judge.layout).sizes) num (fun k => by unfold num; split; exacts [(got hq _).1.trans small, (got hp _).1.trans small]) (by rw [sizes]; exact same.1.1.trans many) (fun k lt two ne => by
      rw [sizes] at lt ne ⊢; simp only [Blocks.sizesOf, same.1, same.2.1, q, n, voc, Option.getD_some] at lt ne ⊢; unfold num; split; exacts [(got hq _).2 (by omega), (got hp _).2 (by omega)]) fun s m => by
    rw [sizes] at m ⊢; simp only [Blocks.sizesOf, same.1, q] at m ⊢; unfold num
    have head := member.2.2.2.1 s (s₅ ▸ named.2.2.2 ▸ (congrArg (fun Z : Terms => Z.start) terms ▸ m :))
    rw [if_neg (by omega), Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, head]; rfl
  obtain ⟨s, clip, -, agree, shaped⟩ := onto_at (X := judge.settings.plain judge.schedules.unfed judge.layout) e reads ⟨ends, fk.2.2.1, fun h => (fk.2.2.2.2.2.2 0 h).1.false⟩ holds (absurd rfl) law
  let g : judge.Safeguard := ⟨_, clip_clip _ _, (c.blind _ clip).1.2 (by rw [← Says.Judging.unfed_meaning]; exact shaped fk pitch)⟩
  have kept : Bridge.tensors .guard (judge.layout.laid.getD 0 []) g.1 = Bridge.tensors .guard (judge.layout.laid.getD 0 []) s := by have := guard_clip (of_decide_eq_true few).2.2 w.1 _ clip; rwa [Layout.at, Layout.at, first] at this
  have value k (lt : k < 3 + A.question.length + A.prompt.length) : P.ends.figure (Bridge.tensors .guard (judge.layout.laid.getD 0 []) s) k = num k := by
    have lt' : k < 3 * B.ends.many + B.ends.question + B.ends.prompted.getD 0 := by rw [same.1.1, same.1.2.1, same.2.1, many, q, n]; exact lt
    rw [← same.2.2, figure_eq room (fun i hi => (view s).1 i (per_lt hi)) lt', ← figure, sizes]; rw [sizes] at agree
    exact Finset.sum_congr rfl fun i m => congrArg _ (agree.1 _ le_rfl 0 room.1.1 _ (by have := Finset.mem_range.1 m; have := room.1.2.1; change 5 * (3 * B.ends.many + B.ends.question + B.ends.prompted.getD 0) ≤ _ at this; omega)).symm
  have none : P.ends.test.more.length = 0 := Nat.add_right_cancel (m := 1) (k := 0) many
  refine ⟨g, ?_⟩; obtain ⟨p, u⟩ := A
  simp only [asks, asked, e', List.head?, Option.elim_some, Layout.at, first, KL.Judge.prompt, Model.withQuestion, Model.number, Model.shelf, none, Nat.mul_zero, Nat.add_zero, List.nil_append, Eval.JudgeModelValues.mk.injEq]
  erw [kept, q, n]; dsimp only at value ⊢
  refine ⟨List.ext_getElem (by simp) fun i a b => ?_, List.ext_getElem (by simp) fun i a b => ?_⟩ <;> rw [List.getElem_map, List.getElem_range, value _ (by omega)] <;> unfold num <;> dsimp only
  · rw [if_neg (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ b]; rfl
  · rw [if_pos (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ b]; rfl
/-- **Each member can be committed**, behind the plans' check: some weights hold a model that runs as the given one, and some safeguard holds the given prompt and question. So the bits agree on all requests. -/
theorem everyMemberIsCommitted {name own} (found : Says.Judging.found judge.part = some (name, own)) (M) (member : Eval.IsMember x.read M) (A : Eval.JudgeModelValues) (values : A.IsMember own x.read) :
    ∃ (w : judge.Weights) (s : judge.Safeguard), ∃ N ∈ x.read.opened (judge.tensors w), (Eval.eval x.read N).Equivalent (Eval.eval x.read M) ∧ judge.asks w s = A ∧
      ∀ other (r : Eval.Request), r.text ≠ [] → (judge.asks w s).bit own (Eval.eval x.read N) other r = A.bit own (Eval.eval x.read M) other r := by
  obtain ⟨w, N, m, k⟩ := Proof.members tie planned M member; obtain ⟨s, rfl⟩ := Proof.values tie planned found A values w
  obtain ⟨_, m', o⟩ := judge.opens w tie; cases Option.mem_unique m m'
  obtain ⟨Z, z, -⟩ := Proof.ten judge w
  obtain ⟨read, one⟩ : ∃ read, Says.programs judge.schedules judge.layout judge.statement = [read] := by unfold Says.programs; rw [z]; exact ⟨_, rfl⟩
  have ends := (o read (one ▸ .head _)).ends
  exact ⟨w, s, N, m, k, rfl, fun _ _ => Eval.JudgeModelValues.bit_congr k values ⟨ends.1, ends.2.1⟩⟩
end KL.Final.Judge
