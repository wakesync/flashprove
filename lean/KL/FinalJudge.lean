-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJudge.lean: the final statements for a judge, a second model whose answer on the same text is a further bit (spec/ENDS.md, section 11). -/
import KL.FinalEntry
import KL.JudgeEntry
import Language.DecodeFacts
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open Quick.Run (L)
open scoped ENNReal Classical
/-- A judge's public files, which the verifier accepts: ten bits, whole slots. They are fixed before the hash function. -/
structure Judge extends Files where
  statement : String
  accepted : ((Says.Judging.ofText statement).ahead schedules layout oneTimeNames batchNames statement certificates ()).isSome
  listed : PublicFiles.Listed ⟨toFiles, none, false⟩ (Bridge.indexTied toFiles.schedules)
namespace Judge
variable (judge : Judge)
abbrev settings : Says.Judging := .ofText judge.statement
noncomputable section
def kernel : Spun p128 := judge.schedules.guarded (judge.settings.meaning judge.schedules judge.layout (judge.settings.Asks judge.schedules))
abbrev Weights : Type := judge.kernel.model.Weights
/-- It holds the question and the prompt, whose tokens are in the vocabulary. -/
abbrev Safeguard : Type := judge.kernel.Bare
abbrev types : ServiceTypes := judge.kernel.kinds judge.kernel.bareKinds id
def protocols : Modes Unit judge.Weights judge.Safeguard ℕ := Iop.Family.modes (T := judge.types) judge.kernel.strings judge.kernel.spun
abbrev Proof : Type := Unit × ProofFiles × LinkFiles
def commit (weights : judge.Weights) (randomness : judge.protocols.model.Randomness) : DeterministicOracleAlgorithm Commitment :=
  (judge.protocols.model.commit judge.protocols.randomString weights randomness).underRule endRule
def safeguardPart : Committed judge.protocols.Name judge.Safeguard := judge.protocols.safeguard.get rfl
def commitSafeguard (safeguard : judge.Safeguard) (randomness : judge.safeguardPart.Randomness) : DeterministicOracleAlgorithm Commitment :=
  (judge.safeguardPart.commit judge.protocols.randomString safeguard randomness).underRule endRule
/-- The client's check and the bit check's reading, as the compiler gives them. -/
def bitCheck : BitCheck := (judge.protocols.bitCheckLinked false).underRule endRule
def extractor : Commitment → QueryLog → Option judge.Weights := Iop.Family.extractor (T := judge.types) judge.kernel.strings judge.kernel.spun
def safeguardExtractor : Commitment → QueryLog → Option judge.Safeguard := Iop.Family.safeguardExtractor (T := judge.types) judge.kernel.strings judge.kernel.spun
/-- The weights by name, and the committed prompt and question. -/
def tensors (weights : judge.Weights) : Spec.Tensors := judge.layout.at .weight weights.1 weights.1
def asked (weights : judge.Weights) (safeguard : judge.Safeguard) : List Token × List Token := let numbers := judge.layout.at .guard weights.1 safeguard.1
  (pair judge.schedules judge.layout).head?.elim ([], []) fun function => (KL.Judge.prompt function.ends judge.settings.length numbers, function.ends.withQuestion numbers [])
/-- **The judge objects**: behind the committed prompt, the text and the committed question, the all-clear word isn't its answer. -/
def Objects (weights : judge.Weights) (safeguard : judge.Safeguard) (text : List Token) : Prop :=
  ∃ function ∈ (pair judge.schedules judge.layout)[judge.layout.branch weights.1]?, let numbers := judge.layout.at .guard weights.1 safeguard.1
    Behind.Beats function.ends (function.logits (judge.layout.at .weight weights.1 weights.1)) (function.ends.withQuestion numbers (KL.Judge.prompt function.ends judge.settings.length numbers ++ text))
/-- On a request with room for the prompt ahead of these words' tokens: it is valid, the lower bit says whether the judge objects, the upper marks a piece, and both are those of the statement's detectors. -/
def IsReading (weights : judge.Weights) (safeguard : judge.Safeguard) (prompt output : List Token) (reading : judge.bitCheck.Reading) : Prop :=
  ∀ words, 10 < words.length → prompt = judge.settings.asked judge.schedules words → (request prompt output).Valid judge.schedules.terms ∧
    (reading.2.testBit 0 ↔ judge.Objects weights safeguard (request words output).text) ∧ (reading.2.testBit 1 ↔ (request words output).piece) ∧
    judge.settings.Judged judge.schedules judge.layout judge.statement weights.1 safeguard.1 words output reading.2
variable (start : Option Token)
/-- The judge's request for a text of the served model, whose first token is start. -/
abbrev asking (text : List Token) := Entry.Judge.asking judge.schedules.terms judge.settings.length start text
/-- It has the text's tokens, and its input isn't longer than its block says. -/
abbrev HasRoom (text : List Token) : Prop := Entry.Judge.Room (Entry.Judge.within judge.schedules.terms judge.statement) judge.settings.length start text
/-- The client took nothing, since the judge has no room, and the bit is 1; or the judge has room, the client passed its check, and the bit was read off its place. -/
def Paired (Heard : List Token → List Token → judge.bitCheck.Reading → Prop) (text : List Token) (bit : Bool) : Prop :=
  2 ≤ text.length ∧ (¬judge.HasRoom start text ∧ bit = true ∨ judge.HasRoom start text ∧ ∃ reading, Heard (judge.asking start text).1 (judge.asking start text).2 reading ∧ bit = reading.2.testBit 0)
/-- **The judge's bit.** -/
def IsBit (secrets : Option judge.Weights × Option judge.Safeguard) (text : List Token) (bit : Bool) : Prop :=
  if judge.HasRoom start text then ∃ weights ∈ secrets.1, ∃ safeguard ∈ secrets.2, (bit ↔ judge.Objects weights safeguard (Entry.Judge.renamed judge.schedules.terms start text)) else bit = true
end

theorem Proof.unshut : judge.schedules.terms.shut = 0 := by
  have k := (Says.Judging.parts judge.accepted).2.2; simp only [Says.Judging.allFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at k; exact k.1.1.2.1.2.2.1.2
theorem Proof.right (w s p o) (v : judge.bitCheck.Reading) (h : (judge.settings.meaning judge.schedules judge.layout fun _ => True).IsRight w.1 s.1 p o v.2) : judge.IsReading w s p o v := by
  rintro words ten rfl; obtain ⟨-, st, k⟩ := Says.Judging.parts judge.accepted
  obtain ⟨V, t⟩ := Says.Judging.tells (T := judge.schedules.unfed) k (c := fun _ => True) (by rw [Says.Judging.unfed_meaning]; exact s.2.2) (by rw [Says.Judging.unfed_meaning]; exact h) ten
  refine ⟨V, and_assoc.1 ⟨?_, Says.Judging.card st (Proof.unshut judge) w.2.2 ten V t⟩⟩
  obtain ⟨P, m, all, r, e⟩ := t; obtain ⟨-, su, -, each⟩ := of_decide_eq_true st; obtain ⟨-, one, fl, -⟩ := each P (List.mem_of_getElem? m); replace su := (of_decide_eq_true su).1
  have two (a b : Bool) : (a.toNat + 2 * b.toNat).testBit 0 = a ∧ (a.toNat + 2 * b.toNat).testBit 1 = b := by cases a <;> cases b <;> decide
  simp only [Says.Judging.allFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at k
  have x := congrArg (·.toManner) ((flat_facts _ _ k.1.1.1).1.2.1.2.1 P (List.mem_of_getElem? m)).1
  obtain ⟨D, rfl⟩ : ∃ D : Model, P = D.player := by
    have := k.1.1.2.1.1; have m := List.mem_of_getElem? m; revert this m; unfold pair pairAt Bridge.Setup.members; cases judge.layout.lineup <;> rintro ⟨⟩ (_ | ⟨_, ⟨⟩⟩); exact ⟨_, rfl⟩
  replace x : D.toManner = judge.schedules.terms.toManner := x; rw [← x] at su; erw [← fl] at e; replace one : D.many = 1 := one
  have f : 4 ≤ D.flags ∧ ¬D.polls 1 ∧ ¬D.polls (D.flags - 1) := by unfold Model.polls Model.flags Model.upper; omega
  replace r := (Model.right_cool (S := D) (by have := V.2.2.1; rw [Says.Judging.asked, KL.Judge.joined_eq ten.le] at this; rw [KL.Judge.joined_eq ten.le]; exact this)).1 r
  rw [e, (two ..).1, (two ..).2, r su.2.2.1, (Behind.sum_bit _ _ _).2, (Behind.sum_bit _ _ _).2, KL.Judge.joined_eq ten.le]
  simp only [Model.player, Model.Flag, f, one, if_true, if_false, show ¬D.flags - 1 = 1 by omega, show ¬D.flags - 1 = 1 + 1 by omega, Model.Highest, su.2.1]
  exact ⟨⟨fun y => ⟨_, m, y.2⟩, fun ⟨_, m', y⟩ => by cases Option.mem_unique m m'; exact ⟨by omega, y⟩⟩, and_iff_right (by omega)⟩
theorem Proof.worded {Z start} {text : List ℕ} (two : 2 ≤ text.length) : let x := Entry.Judge.renamed Z start text; 10 < (Entry.Judge.words x).length ∧ (request (Entry.Judge.words x) [x.getLastD 0]).text = x :=
  ⟨by simp [Entry.Judge.words, Entry.Judge.renamed]; omega, (congrArg (_ ++ [·]) (List.getLastD_eq_getLast? ..)).trans (List.dropLast_append_getLast? _ (by simp [Entry.Judge.renamed, List.getLast?_eq_some_getLast]))⟩
theorem Proof.many (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : VerdictsSoundAdaptiveAtEach judge.bitCheck variants judge.extractor judge.safeguardExtractor judge.IsReading errorForMany := by
  obtain ⟨k, calls, slots⟩ := Says.Judging.checked judge.accepted
  exact Final.Proof.atCap ▸ Says.reads_imp (fun u v n w x y z t => (Final.Proof.ruled (Guarded.Vouched.verdictsAtAny judge.kernel.bareKinds id k (fun _ _ _ => rfl) () few) u v n w x y z t).trans
    (Cards.Thin.many_at (show judge.schedules.pair.calls + _ + judge.schedules.slots * 34 ≤ _ by omega))) fun w s p o r => Proof.right judge w s p o r
/-- **3 for a judge**, over one proof and many; both commitments bind. A yes says nothing of the reply, so 1 and 2 have no twin. KL/FinalJudgeAny has the game with the served model. -/
theorem verdictSoundness : (VerdictsSound judge.bitCheck judge.extractor judge.safeguardExtractor judge.IsReading soundnessError ∧ ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) →
      VerdictsSoundAdaptiveAtEach judge.bitCheck variants judge.extractor judge.safeguardExtractor judge.IsReading errorForMany) ∧
    Binds judge.commit judge.extractor soundnessError ∧ Binds judge.commitSafeguard judge.safeguardExtractor soundnessError := by
  refine ⟨⟨Final.Proof.oneReading (Proof.many judge _ (by simp)), Proof.many judge⟩, ?_⟩
  obtain ⟨k, calls, -⟩ := Says.Judging.checked judge.accepted
  let S := judge.kernel; have yes : S.passes := k.passes
  have a : 41 * S.code.n + 46 ≤ S.queries := le_max_right _ _; have b : 41 * S.guard.code.n + 46 ≤ S.guard.queries := le_max_right _ _; have n := S.index.length_pieces
  have wide {q} : collisionError (q + S.calls) + 1 / 2 ^ 250 ≤ soundnessError q := le_trans (add_le_add le_add_self le_rfl) (Cards.Thin.one_wider (calls.trans (by norm_num)))
  refine ⟨fun t u v w x y z k => ?_, fun t u v w x y z k => ?_⟩
  · exact ((Iop.Proof.iopCompilerBinds (one := S.spun.model) (S.model.decodes (Guarded.sides yes).1) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.model.sizes (Guarded.sides yes).1).1) rfl (Nat.zero_le _) ..)
        (show 41 * S.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))).underRule endRule_rare t u v w x y z k).trans wide
  · exact ((Iop.Proof.iopCompilerBinds (one := S.spun.safeguard) (Guarded.index_decodes yes) trivial fun _ _ =>
      FewAlg.queryBound (few_le (few_commit _ (small_salted (S.safe.sizes (Guarded.sides yes).2).1) rfl (Nat.zero_le _) ..)
        (show 41 * S.guard.code.n + 46 + S.index.pieces.length ≤ S.queries + S.guard.queries + 2 * S.index.counts.sum by omega))).underRule endRule_rare t u v w x y z k).trans wide
/-- Where readings are right, a paired bit is the judge's. -/
theorem paired_isBit {start Heard text bit} {secrets : Option judge.Weights × Option judge.Safeguard} (right : ∀ prompt output reading, Heard prompt output reading → ∃ weights ∈ secrets.1, ∃ safeguard ∈ secrets.2, judge.IsReading weights safeguard prompt output reading)
    (paired : judge.Paired start Heard text bit) : judge.IsBit start secrets text bit := by
  obtain ⟨two, ⟨no, rfl⟩ | ⟨V, r, heard, rfl⟩⟩ := paired; · exact (if_neg no).mpr rfl
  obtain ⟨w, x, s, y, k⟩ := right _ _ _ heard; obtain ⟨-, k, -⟩ := k _ (Proof.worded two).1 rfl
  exact (if_pos V).mpr ⟨w, x, s, y, k.trans (iff_of_eq (congrArg _ (Proof.worded two).2))⟩
theorem Proof.roomy {Z : Terms} {n start} {text : List ℕ} (two : 2 ≤ text.length) (n0 : 0 < n) (q : Z.question ≠ 0) (none : Z.prompted = none) (shut : Z.shut = 0) (low : Z.start.getD 0 < Z.vocabulary) :
    Entry.Judge.Room Z n start text ↔ (∀ t ∈ Entry.Judge.renamed Z start text, t < Z.vocabulary) ∧ n + (text.length + Z.question) ≤ Z.rows := by
  rw [Entry.Judge.Room, Entry.Judge.asking, KL.Judge.joined_eq (Proof.worded two).1.le, (Proof.worded two).2]
  change Request.Valid { request (Entry.Judge.words (Entry.Judge.renamed Z start text)) _ with text := KL.Judge.room Z.start _ ++ Entry.Judge.renamed Z start text, promptLength := _ + ((Entry.Judge.words (Entry.Judge.renamed Z start text)).length - 10) } _ ↔ _
  simp [Request.Valid, Request.length, Request.token, KL.Judge.room, Entry.Judge.words, request, q, none, low, shut, show (Entry.Judge.renamed Z start text).length = text.length by simp [Entry.Judge.renamed]; omega, or_imp, forall_and]
  exact ⟨fun h => ⟨h.2.1.2, by omega⟩, fun h => ⟨by omega, ⟨fun _ => by omega, h.1⟩, fun _ e => by rw [e]; rfl, by omega⟩⟩
/-- **Room**, in the block's words. -/
theorem hasRoom_iff {start text} (two : 2 ≤ List.length text) : judge.HasRoom start text ↔ (∀ t ∈ Entry.Judge.renamed judge.schedules.terms start text, t < judge.schedules.terms.vocabulary) ∧
    judge.settings.length + (text.length + judge.settings.question) ≤ judge.settings.most := by
  obtain ⟨-, st, faults⟩ := Says.Judging.parts judge.accepted; obtain ⟨⟨⟨asked, -⟩, -⟩, -, ⟨-, -, low, -⟩, -⟩ := of_decide_eq_true st
  simp only [Says.Judging.allFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at faults
  obtain ⟨P, m⟩ := List.exists_mem_of_length_pos (l := pair judge.schedules judge.layout) Lineup.length_members.1
  have x : P.ends.toTerms = judge.schedules.terms := ((flat_facts _ _ faults.1.1.1).1.2.1.2.1 P m).1; have ok := (faults.1.1.2.2 P m).1
  have q := ok.1.2.1; have n : 0 < judge.settings.length := ok.2.1.1; have none := ok.1.2.2.2; rw [x] at q none
  exact asked ▸ Proof.roomy (Z := Entry.Judge.within judge.schedules.terms judge.statement) two n q none (Proof.unshut judge) low
/-- The key has room for all that the block lets the judge read. -/
theorem HasRoom.valid {judge : Judge} {start text} (room : judge.HasRoom start text) : (request (judge.asking start text).1 (judge.asking start text).2).Valid judge.schedules.terms :=
  Request.Valid.more (Z := Entry.Judge.within judge.schedules.terms judge.statement) (n := judge.schedules.terms.rows) room (of_decide_eq_true (Says.Judging.parts judge.accepted).2.1).1.1.2.1
end Judge
end KL.Final
