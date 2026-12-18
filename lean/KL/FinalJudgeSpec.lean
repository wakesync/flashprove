-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJudgeSpec.lean: the bit of a judge in the words of the spec. -/
import KL.FinalJudgeParts
import KL.JudgeTie
import KL.EvalOuter
import KL.ReadOpens
import KL.ReadScore
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Dsl (Inputs)
noncomputable section
namespace Judge
variable (judge : Judge) (weights : judge.Weights) (safeguard : judge.Safeguard)
def asks : Eval.JudgeModelValues := ⟨(judge.asked weights safeguard).1, (judge.asked weights safeguard).2⟩
/-- The model runs as the program in the weights. -/
def Opens (spec : Dsl.Spec) (model : Eval.LanguageModel) : Prop := ∀ read ∈ Says.programs judge.schedules judge.layout judge.statement, let program := read (judge.tensors weights)
  Eval.Opens spec model (program.2.meaning program.1) (Says.rows judge.schedules judge.layout)
theorem Proof.lone : ∃ Z, judge.layout.lineup = .ten Z ∧ judge.layout.laid.length = 1 ∧ 0 < judge.settings.length ∧ ∀ P ∈ pair judge.schedules judge.layout, P.ends.toTerms = judge.schedules.terms := by
  have k := (Says.Judging.parts judge.accepted).2.2; simp only [Says.Judging.allFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at k
  obtain ⟨Z, z⟩ : ∃ Z, judge.layout.lineup = .ten Z := by have := k.1.1.2.1.1; revert this; cases judge.layout.lineup <;> rintro ⟨⟩; exact ⟨_, rfl⟩
  obtain ⟨P, m⟩ : ∃ P, P ∈ pair judge.schedules judge.layout := by simp only [pair, pairAt, Bridge.Setup.members, z]; exact ⟨_, .head _⟩
  exact ⟨Z, z, k.1.1.2.1.2.1, (k.1.1.2.2 P m).1.2.1.1, fun P m => ((flat_facts _ _ k.1.1.1).1.2.1.2.1 P m).1⟩
theorem Proof.ten : ∃ Z, judge.layout.lineup = .ten Z ∧ judge.layout.laid.length = 1 ∧ judge.layout.branch weights.1 = 0 ∧ 0 < judge.settings.length ∧ ∀ P ∈ pair judge.schedules judge.layout, P.ends.toTerms = judge.schedules.terms := by
  obtain ⟨Z, z, one, rest⟩ := Proof.lone judge; obtain ⟨⟨⟨_, f, -⟩, -⟩, -⟩ := weights.2.2; obtain ⟨P, f, -⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans f)
  have := (List.getElem?_eq_some_iff.1 f).1; simp only [pair, pairAt, Bridge.Setup.members, z] at this; exact ⟨Z, z, one, Nat.lt_one_iff.1 this, rest⟩
theorem Proof.bit_iff {A : Eval.JudgeModelValues} {own : Dsl.Judge} {R : Eval.Run} {start} {r : Eval.Request} {Z : Terms} (first : own.start_token = Z.start) (two : 2 ≤ r.text.length) : let x := Entry.Judge.renamed Z start r.text
    A.bit own R start r ↔ ¬((∀ t ∈ x, t < R.vocab) ∧ A.prompt.length + (x.length + A.question.length) ≤ own.max_input) ∨ R.greedy (A.prompt ++ x ++ A.question) ≠ own.expect := by
  unfold Eval.JudgeModelValues.bit Entry.Judge.renamed; rw [first]; generalize r.text = l at two; obtain _ | ⟨_, l⟩ := l; · cases two
  cases start <;> cases Z.start <;> simp only [decide_eq_true_iff, List.length_append, not_and_or, not_forall, not_lt, not_le, exists_prop, or_assoc, Nat.add_assoc] <;> rfl
variable {judge} {x : Inputs} (tie : x.Judges judge.schedules judge.layout judge.statement) {name own} (found : Says.Judging.found judge.part = some (name, own))
include found
theorem Proof.settings : let J := judge.settings; J.length = own.prompt_length ∧ J.question = own.question_length ∧ J.most = own.max_input ∧ J.clear = own.expect ∧ J.start = own.start_token := by
  rw [show judge.settings = .of (name, own) from congrArg (Option.elim · _ _) found]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
include tie
omit found in
/-- Prompt and question are read off the numbers by the text alone. -/
theorem judgeIn_eq (g) : x.spec.judgeIn g = (pair judge.schedules judge.layout).head?.elim ⟨[], []⟩ fun P => ⟨KL.Judge.prompt P.ends judge.settings.length g, P.ends.withQuestion g []⟩ := by
  obtain ⟨⟨name, own⟩, found, judging, -⟩ := tie.judging; obtain ⟨Z, z, -, -, terms⟩ := Proof.lone judge; obtain ⟨a, b, -⟩ := Proof.settings found
  have named := (Proof.named judge).1.1; have line := tie.seated.1.2.2.2; have one := (of_decide_eq_true (Says.Judging.parts judge.accepted).2.1).2.2.2
  obtain ⟨P, e⟩ : ∃ P, pair judge.schedules judge.layout = [P] := by simp only [pair, pairAt, Bridge.Setup.members, z]; exact ⟨_, rfl⟩
  rw [e] at terms line one; replace terms := congrArg (·.question) (terms _ (.head _)); replace line := line _ (.head _); replace one := Nat.add_right_cancel (m := 1) (k := 0) (one _ (.head _)).2.1
  rw [Dsl.Spec.judgeIn, judging, Option.elim_some]; simp only [e, List.head?, Option.elim_some, ← a, ← b, ← named, ← terms]
  simp only [KL.Judge.prompt, Model.withQuestion, Model.number, Model.shelf, Model.figure, Eval.Shelf.tokens, Eval.Shelf.figure, Eval.valuesIn, one, line, Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.nil_append]
omit found in
theorem asks_eq : judge.asks weights safeguard = x.spec.judgeIn (judge.layout.at .guard weights.1 safeguard.1) := by
  rw [judgeIn_eq tie, asks, asked]; cases (pair judge.schedules judge.layout).head? <;> rfl
/-- **They are a member of the block.** -/
theorem judgeIn_isMember : (x.spec.judgeIn (Bridge.tensors .guard (judge.layout.laid.getD 0 []) safeguard.1)).IsMember own x.read := by
  obtain ⟨Z, z, one, some, terms⟩ := Proof.lone judge; have named := (Proof.named judge).1.1; rw [judgeIn_eq tie]
  have p := Says.Judging.prompted (T := judge.schedules) (c := judge.settings.Asks judge.schedules) ⟨by rw [z], one⟩ safeguard.2.2 0; have q := safeguard.2.2.1.2 0 (by decide)
  have su := of_decide_eq_true (Says.Judging.parts judge.accepted).2.1; obtain ⟨P, m⟩ : ∃ P, P ∈ pair judge.schedules judge.layout := by simp only [pair, pairAt, Bridge.Setup.members, z]; exact ⟨_, .head _⟩
  have low : own.expect < judge.schedules.terms.vocabulary := by rw [← (Proof.settings found).2.2.2.1, ← su.1.1.2.2.1 P m, ← terms P m]; exact (Model.ranked_is ((of_decide_eq_true su.2.1).2.1 P m).2.2.2.1).2.2
  have few : own.max_input ≤ x.read.context := ((Proof.settings found).2.2.1 ▸ su.1.1.2.1 :).trans tie.seated.2.2.2; clear m
  rw [Eval.JudgeModelValues.IsMember, ← tie.seated.2.1, ← (Proof.settings found).2.2.2.2, ← (Proof.named judge).1.2.2.2, ← (Proof.settings found).1, ← (Proof.settings found).2.1, ← named]
  simp only [guarding, guardingAt, pair, pairAt, Bridge.Setup.members, z] at p q terms ⊢
  replace p := p _ rfl; replace q := (q _ rfl).2.2; rw [← terms _ (.head _)]
  refine ⟨(List.length_map _).trans List.length_range, (List.length_map _).trans List.length_range, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun k m => ?_, List.forall_mem_map.2 fun k m => ?_⟩, fun s m => ?_, terms _ (.head _) ▸ low, few⟩
  · exact (Int.toNat_lt (p.1 k (List.mem_range.1 m)).1).2 (p.1 k (List.mem_range.1 m)).2
  · exact (Int.toNat_lt (q k (List.mem_range.1 m)).1).2 (q k (List.mem_range.1 m)).2
  · refine (List.head?_map.trans (congrArg _ (List.head?_range.trans (if_neg some.ne')))).trans (congrArg Option.some ?_); exact congrArg Int.toNat (p.2 s m)
theorem asks_isMember : (judge.asks weights safeguard).IsMember own x.read := by
  obtain ⟨-, -, -, first, -⟩ := Proof.ten judge weights; rw [asks_eq weights safeguard tie, Layout.at, first]; exact judgeIn_isMember safeguard tie found
omit tie found in
theorem Opens.member {weights spec model} (opens : judge.Opens weights spec model) : Eval.IsMember spec model := by
  obtain ⟨Z, z, -⟩ := Proof.ten judge weights; unfold Opens Says.programs at opens; rw [z] at opens; exact (opens _ (.head _)).member
variable {weights safeguard} in
/-- **The bit is the Judge's**, on the model in the weights. -/
theorem bit_isTheSpecs {model start Heard bit} {r : Eval.Request} (opens : judge.Opens weights x.read model) (right : ∀ prompt output reading, Heard prompt output reading → judge.IsReading weights safeguard prompt output reading)
    (paired : judge.Paired start Heard r.text bit) : bit = (judge.asks weights safeguard).bit own (Eval.eval x.read model) start r := by
  obtain ⟨Z, z, -, first, -, -⟩ := Proof.ten judge weights; obtain ⟨two, h⟩ := paired; have sizes := asks_isMember weights safeguard tie found; have named := (Proof.named judge).1
  obtain ⟨read, m⟩ : ∃ read, read ∈ Says.programs judge.schedules judge.layout judge.statement := by unfold Says.programs; rw [z]; exact ⟨_, .head _⟩
  have ends := (opens _ m).ends; have room := judge.hasRoom_iff (start := start) two; obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := Proof.settings found; rw [s₁, s₂, s₃] at room
  have len : (Entry.Judge.renamed judge.schedules.terms start r.text).length = r.text.length := by simp [Entry.Judge.renamed]; omega
  have same : (judge.asks weights safeguard).bit own (Eval.eval x.read model) start r ↔ (¬judge.HasRoom start r.text ∨ (Eval.eval x.read model).greedy
      ((judge.asks weights safeguard).prompt ++ Entry.Judge.renamed judge.schedules.terms start r.text ++ (judge.asks weights safeguard).question) ≠ own.expect) := by
    refine (Proof.bit_iff (named.2.2.2.trans s₅).symm two).trans ?_; rw [room, ← len, ends.1, sizes.1, sizes.2.1, tie.seated.2.1]
  rw [Bool.eq_iff_iff, same]; obtain ⟨no, rfl⟩ | ⟨yes, v, heard, rfl⟩ := h; · exact iff_of_true rfl (.inl no)
  obtain ⟨-, -, -, -, P, a, _, b, fits, bits, c, d⟩ := right _ _ _ heard _ (Proof.worded two).1 rfl
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 c; have o := opens _ (List.mem_of_getElem? b)
  rw [d]; simp only [Says.Judging.guards, List.zipIdx, List.map, Says.number, List.foldr, StatementLanguage.Detector.bit, List.take_append_drop]
  rw [show (request _ (judge.asking start r.text).2).text = _ from (Proof.worded two).2]
  have e : judge.asks weights safeguard = ⟨KL.Judge.prompt P.ends judge.settings.length (judge.layout.at .guard weights.1 safeguard.1), P.ends.withQuestion (judge.layout.at .guard weights.1 safeguard.1) []⟩ := by
    rw [first, ← List.head?_eq_getElem?] at a; simp only [asks, asked, Option.mem_def.1 a, Option.elim_some]
  have few : ((judge.asks weights safeguard).prompt ++ Entry.Judge.renamed judge.schedules.terms start r.text ++ (judge.asks weights safeguard).question).length ≤ Says.rows judge.schedules judge.layout := by
    have := (room.1 yes).2; have := named.2.1; have := fits.2.2.1.1; simp only [List.length_append, sizes.1, sizes.2.1, len]; omega
  rw [← Eval.answer_eq o.same fits.2.2.2.2 (by simp only [List.length_append]; omega) few, ← show P.ends.clear = own.expect from (named.2.2.1 P (List.mem_of_getElem? a)).trans s₄]
  rw [e, List.append_assoc] at few ⊢
  rw [(show ∀ a b : Bool, (a.toNat + 2 * (b.toNat + 2 * 0)).testBit 0 = a by decide)]
  rename_i read'; have wide : (read' (judge.tensors weights)).1.context = ((read' (judge.tensors weights)).2.meaning (read' (judge.tensors weights)).1).context := by cases (read' _).2 <;> rfl
  refine (Bool.or_eq_true_iff.trans (or_congr (iff_of_false (fun h => ?_) (not_not.2 yes)) ?_))
  · exact (few.trans (fits.2.2.1.2.trans_eq wide)).not_gt (of_decide_eq_true h)
  · exact bne_iff_ne
omit tie found in
theorem Proof.beats {S : Model} (ranked : S.ranked) {f g : ℕ → ℤ} (same : ∀ v < S.vocabulary, f v = g v) : (∃ v < S.vocabulary, f S.clear < S.rank f v) ↔ Eval.firstMaximum g (S.vocabulary - 1) ≠ S.clear := by
  have low := (Model.ranked_is ranked).2.2; obtain ⟨a, b⟩ := first_spec S.vocabulary g; replace a := a (by omega); rw [Eval.first_wire]; unfold FlashProve.largest at b
  simp only [Model.rank_eq, ranked, true_and]; generalize FlashProve.firstMaximum .. = y at a b
  refine ⟨fun ⟨v, m, h⟩ e => ?_, fun e => ⟨y, a, ?_⟩⟩
  · have := b v m; rw [same _ m, same _ low, ← e] at h; omega
  have := b _ low; rw [same _ a, same _ low]; split_ifs at this ⊢ <;> omega
variable {weights} in
/-- On each text that fits the key, the judge objects just if the model's answer isn't the expected one. -/
theorem objects_iff {model text} (opens : judge.Opens weights x.read model) (few : own.prompt_length + (List.length text + own.question_length) ≤ judge.schedules.terms.rows) : let A := judge.asks weights safeguard
    judge.Objects weights safeguard text ↔ (Eval.eval x.read model).greedy (A.prompt ++ text ++ A.question) ≠ own.expect := by
  obtain ⟨Z, z, -, first, some, terms⟩ := Proof.ten judge weights; obtain ⟨named, su, ⟨-, -, -, rows⟩, -⟩ := of_decide_eq_true (Says.Judging.parts judge.accepted).2.1
  obtain ⟨s₁, -, -, s₄, -⟩ := Proof.settings found; have sizes := asks_isMember weights safeguard tie found; have reads := Says.reads su
  obtain ⟨⟨⟨_, f, F⟩, -⟩, -⟩ := weights.2.2; obtain ⟨P, g, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans f)
  have ranked : P.ends.ranked := ((of_decide_eq_true su).2.1 P (List.mem_of_getElem? g)).2.2.2.1
  obtain ⟨_, e⟩ : ∃ P, pair judge.schedules judge.layout = [P] := by simp only [pair, pairAt, Bridge.Setup.members, z]; exact ⟨_, rfl⟩
  have m := List.mem_of_getElem? g; have := e ▸ m; cases List.mem_singleton.1 this
  obtain ⟨read, one⟩ : ∃ read, Says.programs judge.schedules judge.layout judge.statement = [read] := by unfold Says.programs; rw [z]; exact ⟨_, rfl⟩
  rw [e, one] at reads; obtain ⟨_, -, ⟨-, logit⟩, -⟩ := (List.forall₂_cons.1 reads).1 _ F; have o := opens read (one ▸ .head _)
  have wide : (Eval.eval x.read model).vocab = P.ends.vocabulary := o.ends.1.trans (tie.seated.2.1.symm.trans (congrArg (·.vocabulary) (terms P m)).symm)
  intro A; have is : A = ⟨KL.Judge.prompt P.ends judge.settings.length (judge.layout.at .guard weights.1 safeguard.1), P.ends.withQuestion (judge.layout.at .guard weights.1 safeguard.1) []⟩ := by simp only [A, asks, asked, e, List.head?, Option.elim_some]
  rw [Eval.Run.greedy, wide, ← s₄, ← named.1.2.2.1 P m, ← Proof.beats ranked fun v k => Int.cast_injective (α := ℚ) <| (logit _ v).symm.trans (o.same.logit (A.prompt ++ text ++ A.question) (by simp only [List.length_append, A, sizes.1]; omega) (by simp only [List.length_append, A, sizes.1, sizes.2.1]; omega) v (wide ▸ k)), is]
  simp only [Model.withQuestion, List.nil_append]; exact ⟨fun ⟨_, k, h⟩ => by cases Option.mem_unique k g; exact h, fun h => ⟨P, g, h⟩⟩
omit tie found in
/-- The bit that the key's files give a text. -/
def Bit (start : Option ℕ) (text : List ℕ) : Prop := ¬judge.HasRoom start text ∨ judge.Objects weights safeguard (Entry.Judge.renamed judge.schedules.terms start text)
theorem bit_iff {model start} {r : Eval.Request} (opens : judge.Opens weights x.read model) (two : 2 ≤ r.text.length) : Bit weights safeguard start r.text ↔ (judge.asks weights safeguard).bit own (Eval.eval x.read model) start r := by
  obtain ⟨a, b, c, -, d⟩ := Proof.settings found; have named := (Proof.named judge).1; have sizes := asks_isMember weights safeguard tie found
  obtain ⟨Z, z, -⟩ := Proof.lone judge; have o := opens; unfold Opens Says.programs at o; rw [z] at o; have wide := (o _ (.head _)).ends.1
  have len : (Entry.Judge.renamed judge.schedules.terms start r.text).length = r.text.length := by simp only [Entry.Judge.renamed, List.length_cons, List.length_tail]; omega
  refine .trans ?_ (Proof.bit_iff (Z := judge.schedules.terms) (named.2.2.2.trans d).symm two).symm; rw [Bit, judge.hasRoom_iff two, wide, ← tie.seated.2.1, sizes.1, sizes.2.1, len, a, b, c]
  exact or_congr_right' fun room => objects_iff safeguard tie found opens (len ▸ (not_not.1 room).2.trans (c ▸ named.2.1 :))
end Judge
end
end KL.Final
