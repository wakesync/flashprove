-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.JudgedArgument
import KL.FinalWholeOrder
import Proofs.Tie.Wire

/-! A request for a spec with a judge, and its two parts. -/

noncomputable section
open scoped Classical
namespace Proofs.Pair.Judged
open Statements KL
variable {s t : Statements.Spec} {name own}

theorem one (k : s.IsJudgedBy t (name, own)) : ∃ B, s.blocks = [B] ∧ B.judges = [(name, own)] ∧ B.reveal.Nodup ∧ name ∈ B.reveal := by
  obtain ⟨⟨⟨⟨few, each⟩, -⟩, -, judge, told⟩, -⟩ := k; unfold Dsl.Spec.judges at judge
  obtain e | ⟨B, e⟩ := (Nat.le_one_iff_eq_zero_or_eq_one.1 few).imp List.length_eq_zero_iff.1 List.length_eq_one_iff.1 <;> rw [e] at judge; · cases judge
  exact ⟨B, e, (List.append_nil _).symm.trans judge, (each B (e ▸ .head _)).2.1, (told B (e ▸ .head _)).1⟩
theorem reads (k : s.IsJudgedBy t (name, own)) : ∀ rule ∈ s.outerFlag, ∀ y ∈ rule.reads, (s.inner.blocks.flatMap (·.shown) ++ s.outerBits).count y = 1 := fun rule m y i => by
  obtain ⟨B, e, judge, apart, -⟩ := one k
  obtain ⟨a, v, b, c⟩ := ((k.1.2.2.2 B (e ▸ .head _)).2 rule m).2 y i
  exact Eval.reads_once e judge apart (k.1.1.1.2 B (e ▸ .head _)).1 a b c

/-- Putting files in changes neither items nor names. -/
theorem resolved (s : Statements.Spec) : let w := Eval.resolve s.toSpec s.contents
    w.inner = s.resolvedText ∧ w.judges = s.judges ∧ w.outerFlag = s.outerFlag ∧ w.start = s.start ∧ w.blocks.flatMap (·.reveal) = s.blocks.flatMap (·.reveal) ∧
      s.resolvedText.blocks.flatMap (·.shown) = s.inner.blocks.flatMap (·.shown) ∧ s.resolvedText.blocks.flatMap Entry.wiredIn = s.inner.blocks.flatMap Entry.wiredIn := by
  simp only [Statements.Spec.resolvedText, Eval.resolve, Dsl.Spec.filled, Dsl.Spec.inner, Dsl.Spec.judges, Dsl.Spec.outerFlag, Dsl.Spec.start, List.map_map, List.flatMap_map, List.findSome?_map, List.head?_map, Option.bind_map]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl

/-- The judge's relation is that of the language, on the text that the judge reads. -/
theorem judge_iff (k : s.IsJudgedBy t (name, own)) (U H) : let y := (tensorReaders.model t.resolvedText U, tensorReaders.judge t.toSpec H); let T := t.onTensors tensorReaders
    (T.IsModel U ∧ judgeModelRelation.AreConstraints T H ↔ Eval.JudgeModels.IsMember [y] s.toSpec s.judgeModel) ∧
      ∀ r, T.JudgeBit U H (judgeText s own r) ↔ y.2.bit own (Eval.eval (s.judgeModel own.model) y.1) s.start r = true := by
  intro y T
  have is : T.judge = some own := congrArg (Option.map _) k.2.1.1
  have alone (M) : (Eval.IsMember t.resolvedText M ↔ Eval.IsMember t.resolvedText.modelAlone M) ∧ Eval.eval t.resolvedText.modelAlone M = Eval.eval t.resolvedText M := by cases M <;> exact ⟨.rfl, rfl⟩
  refine ⟨?_, fun r => ?_⟩
  · simp only [Eval.JudgeModels.IsMember, k.1.2.2.1, List.forall₂_cons, List.Forall₂.nil, and_true, judgeModelRelation, is, Option.mem_def, Option.some.injEq, exists_eq_left', ← k.2.2.2]
    exact and_congr ((Tie.served_model _).trans (alone _).1) .rfl
  simp only [SpecOnTensors.JudgeBit, is, Option.mem_def, Option.some.injEq, exists_eq_left', ← k.2.2.2, (alone _).2]
  unfold Eval.JudgeModelValues.bit judgeText; simp only [Eval.Request.text, List.append_nil]
  cases s.start <;> cases own.start_token <;> rfl

variable (pp : Statements.PublicParameters flashProveChecker) (k : pp.spec.IsJudgedBy t (name, own))
local notation "s" => pp.spec
local notation "text" => pp.spec.resolvedText
theorem names (G R r) : ((Dsl.Spec.blocksIn text G).flatMap (·.revealed R r)).map (·.1) = (s).inner.blocks.flatMap (·.shown) :=
  let ⟨⟨_, _, _, _, h⟩, _⟩ := Tie.seat pp.passes; (Eval.wire_named h G R r).1.trans (resolved s).2.2.2.2.2.1
local notation "set" => tensorReaders.constraints pp.spec.resolvedText
theorem served_one {M G r} : specRelation.IsValid (s).served M ⟨set G, []⟩ r ↔ Eval.IsValid text M (set G) r.toRequest r.bits :=
  let ⟨⟨_, _, _, _, h⟩, _⟩ := Tie.seat pp.passes; (Tie.served_iff pp.passes).trans (Tie.one_set pp.passes G ▸ Tie.all_one pp.passes (Tie.one_set pp.passes G ▸ Tie.instances h G))
theorem named {M G r} (v : specRelation.IsValid (s).served M ⟨set G, []⟩ r) : r.bits.map (·.1) = (s).inner.blocks.flatMap (·.shown) :=
  (congrArg (List.map _) ((Tie.served_iff pp.passes).1 v).2.2.1).trans (names pp ..)
include k
theorem valid_iff {M G y} {r : Statements.Request} : specRelation.IsValid s M ⟨set G, [y]⟩ r ↔ ∃ l, specRelation.IsValid (s).served M ⟨set G, []⟩ ⟨r.toRequest, l⟩ ∧
      r.bits = Eval.inOrder (s).toSpec (Eval.withOuterFlag (s).toSpec ⊥ (l ++ [(name, y.2.bit own (Eval.eval ((s).judgeModel own.model) y.1) (s).start r.toRequest)])) := by
  obtain ⟨a, b, c, d, e, -⟩ := resolved s
  simp only [Eval.IsValidWithJudgeModels, a, Eval.JudgeModels.bits, b, d, k.1.2.2.1, List.zipWith_cons_cons, List.zipWith_nil_left]
  refine exists_congr fun l => (and_congr_left' (served_one pp (r := ⟨r.toRequest, l⟩)).symm).trans (and_congr_right fun v => iff_of_eq (congrArg (r.bits = ·) ?_))
  rw [Eval.inOrder, e, ← Eval.inOrder, Eval.withOuterFlag, c, ← Eval.withOuterFlag, Eval.withOuterFlag_congr (reads k) (by rw [List.map_append, show l.map _ = _ from named pp v, Dsl.Spec.outerBits, k.1.2.2.1]; rfl)]
theorem constraints_whole {G U H} (a : specRelation.AreConstraints (s).served ⟨set G, []⟩) (u : (t.onTensors tensorReaders).IsModel U) (v : judgeModelRelation.AreConstraints (t.onTensors tensorReaders) H) :
    specRelation.AreConstraints s ⟨set G, [(tensorReaders.model t.resolvedText U, tensorReaders.judge t.toSpec H)]⟩ :=
  ⟨by have := a.1; rwa [Tie.served_text] at this, (judge_iff k U H).1.1 ⟨u, v⟩⟩
/-- **Both parts give the whole.** -/
theorem holds_whole {W G U H r} {bit : Bool} (a : specRelation.Holds (s).served (tensorReaders.model text W) ⟨set G, []⟩ r)
    (b : judgeModelRelation.Holds (t.onTensors tensorReaders) U H (judgeText s own r.toRequest, bit)) :
    specRelation.Holds s (tensorReaders.model text W) ⟨set G, [(tensorReaders.model t.resolvedText U, tensorReaders.judge t.toSpec H)]⟩
      ⟨r.toRequest, Eval.inOrder (s).toSpec (Eval.withOuterFlag (s).toSpec ⊥ (r.bits ++ [(name, bit)]))⟩ :=
  ⟨(Tie.served_model _).1 a.1, constraints_whole pp k a.2.1 b.1 b.2.1, (valid_iff pp k).2 ⟨r.bits, a.2.2, by rw [← Bool.eq_iff_iff.2 (Iff.trans b.2.2 ((judge_iff k U H).2 r.toRequest))]⟩⟩
omit k in
theorem two_le {M G r} (own) (v : specRelation.IsValid (s).served M ⟨set G, []⟩ r) : 2 ≤ (judgeText s own r.toRequest).length := by
  have v := ((served_one pp).1 v).1; have a : 0 < r.prompt.length := List.length_pos_iff.2 v.1; have b : 0 < r.reply.length := List.length_pos_iff.2 v.2.1
  unfold judgeText; split <;> simp only [Eval.Request.text, List.length_cons, List.length_tail, List.length_append] <;> omega
/-- **The whole gives both parts.** -/
theorem parts {M G U H} {r : Statements.Request} (v : specRelation.IsValid s M ⟨set G, [(tensorReaders.model t.resolvedText U, tensorReaders.judge t.toSpec H)]⟩ r) :
    let l := r.bits.filter fun y => y.1 ≠ name ∧ ¬((s).outerFlag.isSome ∧ y.1 = "flag"); let bit : Bool := r.bits.lookup name = some true
    specRelation.IsValid (s).served M ⟨set G, []⟩ ⟨r.toRequest, l⟩ ∧ r.bits = Eval.inOrder (s).toSpec (Eval.withOuterFlag (s).toSpec ⊥ (l ++ [(name, bit)])) ∧
      (bit ↔ (t.onTensors tensorReaders).JudgeBit U H (judgeText s own r.toRequest)) := by
  obtain ⟨l, a, e⟩ := (valid_iff pp k).1 v; obtain ⟨B, one, judge, apart, told⟩ := one k
  obtain ⟨p, q⟩ := Eval.inOrder_parts (x := (name, own)) one judge apart told (l := l) ((named pp a).trans (by unfold Dsl.Spec.inner; rw [one]; exact List.append_nil _))
  dsimp only at p q ⊢; rw [← e] at p q; rw [p, q, (judge_iff k U H).2 r.toRequest]
  exact ⟨a, by simpa using e, by simp⟩
/-- klv policy gives the flag. -/
theorem flag {M G r} (v : specRelation.IsValid (s).served M ⟨set G, []⟩ r) (bit : Bool) :
    Eval.withOuterFlag (s).toSpec ⊥ (r.bits ++ [(name, bit)]) = r.bits ++ [(name, bit)] ++ (Entry.policy (s).toSpec (encode text r).bits fun _ => bit).toList.map ("flag", ·) := by
  obtain ⟨⟨_, _, _, _, h⟩, known, -⟩ := Tie.seat pp.passes; replace v := (Tie.served_iff pp.passes).1 v
  obtain ⟨c, n, -⟩ := Eval.listed_of_valid h known v
  have e := Eval.policy_eq h G (Eval.eval text M) r.toRequest (reads k) (resolved s).2.2.2.2.2.1 (resolved s).2.2.2.2.2.2 (others := fun _ => bit) (f := ⊥)
  dsimp only at e
  rw [← (Eval.toWire_valid (Tie.instances h G) (Tie.nodes h) v (Option.isSome_of_mem n)).2, ← v.2.2.1, Dsl.Spec.outerBits, k.1.2.2.1] at e
  exact e
end Proofs.Pair.Judged
