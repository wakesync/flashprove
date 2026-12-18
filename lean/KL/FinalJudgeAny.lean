-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJudgeAny.lean: a served model and its judge in one game, where the prover picks all public files of both. -/
import KL.FinalAnyMet
import KL.FinalAnyModel
import KL.FinalJudgeParts
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
/-- A judge as klv keep reads it from texts, with any bytes in the places that hold digests. -/
structure PickedJudge where
  judge : Judge
  texts : Sources
  read : papers texts = .ok (judge.schedules, true) ∧ laidBy (laidOf texts) = judge.layout ∧ Entry.hashed texts judge.schedules ∧ judge.schedules.lists = []
  (frame safeguardFrame oneTime safeguardOneTime batch states indexFrame : Bytes)
  /-- The frames of the one-time programs' indexes, unless they stay. -/
  onceFrames : Option (Bytes × Bytes) := none
namespace PickedJudge
variable (picked : PickedJudge)
def schedules : Papers := let T := picked.judge.schedules
  { T with model := { T.model with frame := picked.frame, bound := picked.oneTime, indexFrame := picked.onceFrames.elim T.model.indexFrame (·.1) }, guard := { T.guard with frame := picked.safeguardFrame, bound := picked.safeguardOneTime, indexFrame := picked.onceFrames.elim T.guard.indexFrame (·.2) }, describe := picked.batch
           states := picked.states, indexFrame := picked.indexFrame }
def kernel : Spun p128 := let J := picked.judge; picked.schedules.guarded (J.settings.meaning J.schedules J.layout fun _ => True)
abbrev types : ServiceTypes := picked.kernel.kinds picked.kernel.bareKinds id
def protocols : Modes Unit picked.judge.Weights picked.judge.Safeguard ℕ := Iop.Family.modes (T := picked.types) picked.kernel.strings picked.kernel.spun
def bitCheck : BitCheck := (picked.protocols.bitCheckLinked false).underRule endRule
/-- The test of the digests: each frame names its part of the text, and the batch's program the whole. -/
def tie : DeterministicOracleAlgorithm Bool := Tie.tie picked.texts picked.schedules picked.judge.layout picked.judge.part picked.judge.statement picked.judge.modelPart
def weights (commitment : Commitment) (log : QueryLog) : Option picked.judge.Weights :=
  if Tie.Under picked.schedules picked.judge.layout picked.judge.part false commitment log picked.judge.modelPart then Iop.Family.extractor (T := picked.types) picked.kernel.strings picked.kernel.spun commitment log else none
def safeguard (commitment : Commitment) (log : QueryLog) : Option picked.judge.Safeguard :=
  if Tie.Under picked.schedules picked.judge.layout picked.judge.part true commitment log then Iop.Family.safeguardExtractor (T := picked.types) picked.kernel.strings picked.kernel.spun commitment log else none
def commit (weights : picked.judge.Weights) (randomness : picked.protocols.model.Randomness) := (picked.protocols.model.commit picked.protocols.randomString weights randomness).underRule endRule
def safeguardPart : Committed picked.protocols.Name picked.judge.Safeguard := picked.protocols.safeguard.get rfl
def commitSafeguard (safeguard : picked.judge.Safeguard) (randomness : picked.safeguardPart.Randomness) := (picked.safeguardPart.commit picked.protocols.randomString safeguard randomness).underRule endRule
end PickedJudge
/-- Four commitments: weights and safeguard of the served model, then the judge's. Each proof is of either and brings its files; a judge's is checked and read as in bitCheckOfAnyFiles. -/
def bitCheckWithJudge : BitCheck (Commitment × Commitment × Commitment) where
  ClientFiles := bitCheckOfAnyFiles.ClientFiles ⊕ PickedJudge × Judge.Proof
  Shared := bitCheckOfAnyFiles.Shared ⊕ PickedJudge × Judge.Proof
  Evidence := List Bytes
  Reading := bitCheckOfAnyFiles.Reading ⊕ PickedJudge × Option (Option (Unit × ℕ))
  shared := .map bitCheckOfAnyFiles.shared fun files => (files.1, files.1.bitCheck.shared files.2)
  slot := Sum.elim bitCheckOfAnyFiles.slot fun files => files.1.bitCheck.slot files.2
  check told prompt output
    | .inl files => bitCheckOfAnyFiles.check (told.1, told.2.1) prompt output files
    | .inr (picked, proof) => do pure ((← picked.tie) && (← picked.bitCheck.check (told.2.2.1, proof.2.1.safeguardCommitment) prompt output proof))
  read told
    | .inl shared, evidence => do pure (Option.map .inl ∘ (← bitCheckOfAnyFiles.read (told.1, told.2.1) shared evidence))
    | .inr (picked, shared), evidence => do
      let tied ← picked.tie
      let readings ← picked.bitCheck.read told.2.2 shared evidence
      pure fun slot => some (.inr (picked, if shared.2.1.safeguardCommitment = told.2.2.2 then some (if tied then readings slot else none) else none))
abbrev OtherSecrets : Type := (∀ picked : Picked, Option picked.files.Safeguard) × (∀ picked : PickedJudge, Option picked.judge.Weights) × ∀ picked : PickedJudge, Option picked.judge.Safeguard
def otherSecrets (told : Commitment × Commitment × Commitment) (log : QueryLog) : OtherSecrets := ((·.safeguard told.1 log), (·.weights told.2.1 log), (·.safeguard told.2.2 log))
def TrueOfEither (weights : ∀ picked : Picked, Option picked.files.Weights) (others : OtherSecrets) (prompt output : List Token) : bitCheckWithJudge.Reading → Prop
  | .inl reading => TrueOfItsFiles weights others.1 prompt output reading
  | .inr (picked, reading) => ∃ w ∈ others.2.1 picked, ∀ read ∈ reading, ∃ s ∈ others.2.2 picked, ∀ r ∈ read, picked.judge.IsReading w s prompt output r

namespace Proof
def chair : Seat ⊕ PickedJudge → Chair
  | .inl i => ⟨sourced i.1, i.2⟩
  | .inr x => ⟨{ x with base := ⟨x.judge.toFiles, none, false⟩, meaning := x.judge.settings.meaning x.judge.schedules x.judge.layout fun _ => True
                        read := ⟨x.read.1, by simpa [Entry.hashed] using x.read.2.2.1, by rw [x.read.2.2.2]; rfl⟩
                        unfed := let ⟨_, yes⟩ := Option.isSome_iff_exists.1 x.judge.accepted; unfedBy (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok yes).2.2.2.2).2).2 }, ()⟩
theorem seated_ok : ∀ i, ((chair i).1.kernel.Vouched (1 / 2 ^ 128) perCheck ∧ (chair i).1.kernel.calls ≤ 2 ^ 48) ∧ ∀ σ, Fine σ → ∀ F, let S := (chair i).1.kernel.at ((chair i).1.kernel.index.pieces.map (σ · |>.bytes))
    ∀ f ∈ S.index.sure ++ S.index.far, f.Says { S.toGround with Format := F } (S.batchData (chair i).2) 0
  | .inl i => ⟨(renamed i.1).1, toldAt i.1 i.2⟩
  | .inr x => by
    have c := Says.Judging.checked x.judge.accepted; obtain ⟨_, yes⟩ := Option.isSome_iff_exists.1 x.judge.accepted
    have v : (chair (.inr x)).1.kernel.Vouched (1 / 2 ^ 128) perCheck := c.1.renamed x.oneTime x.safeguardOneTime x.frame x.safeguardFrame fun _ => x.batch
    exact ⟨⟨v, c.2.1⟩, told (chair (.inr x)).1 v yes ⟨(Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok yes).2.2.2.2).2).2, x.judge.listed⟩ ()⟩
@[reducible] def program : Seat ⊕ PickedJudge → Σ S : Guarded p128, S.Mode | .inl i => ⟨i.1.files.kernel, i.2⟩ | .inr x => ⟨x.kernel, ()⟩
theorem roster : AnyFiles.Roster (Guarded.member (program · |>.1) (program · |>.2) (wide <| chair ·)) (up (1 / 2 ^ 128)) (up perCheck) Fine Tie.spelled (fun i => Tie.Known (chair i).1.texts (chair i).1.files.schedules (chair i).1.files.layout) ∧
    ∀ i, (program i).1.passes ∧ (program i).1.calls ≤ 2 ^ 48 := by
  rw [show program = fun i => ⟨(chair i).1.kernel, (chair i).2⟩ from funext fun i => by cases i <;> rfl]
  exact ⟨Guarded.roster (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (seated_ok · |>.1.1) (alike chair) (seated_ok · |>.2), fun i => ⟨(seated_ok i).1.1.passes, (seated_ok i).1.2⟩⟩
theorem extractedAt (x : PickedJudge) (U : ServiceTypes) (c log) {proof} : let S := x.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩
    (∀ w ∈ x.weights c log, w.1 ∈ (Guarded.weightsOf S U proof c log).map (·.1)) ∧ ∀ s ∈ x.safeguard c log, s.1 ∈ (Guarded.bareOf S U proof c log).map (·.1) := by
  refine ⟨fun w m => ?_, fun w m => ?_⟩ <;> obtain ⟨y, a, m⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 m).2
  · obtain ⟨k, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 m; exact Option.map_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨y, a, dif_pos ⟨k.1, trivial⟩⟩, rfl⟩
  cases a; obtain ⟨y, a, m⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨k, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 m
  exact Option.map_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨_, rfl, Option.bind_eq_some_iff.2 ⟨y, a, dif_pos ⟨k.1, trivial⟩⟩⟩, rfl⟩
end Proof
/-- **The commitments fix the judge's bit.** Files under which the same queries yield secrets name one model block and one block, have the same tensors, prompt and question, one first token and one room, and object to the same texts. The batch stands under no commitment (Once.anyJudge_oneText). -/
theorem anyJudge_oneClaim (one other : PickedJudge) {commitment log commitment' log'} : ∀ weights ∈ one.weights commitment log, ∀ weights' ∈ other.weights commitment log,
    ∀ safeguard ∈ one.safeguard commitment' log', ∀ safeguard' ∈ other.safeguard commitment' log', (one.judge.modelPart = other.judge.modelPart ∧ one.judge.part = other.judge.part ∧ one.judge.settings = other.judge.settings ∧
      one.judge.tensors weights = other.judge.tensors weights' ∧ one.judge.asked weights safeguard = other.judge.asked weights' safeguard') ∧ one.judge.asking = other.judge.asking ∧
      one.judge.HasRoom = other.judge.HasRoom ∧ one.judge.Objects weights safeguard = other.judge.Objects weights' safeguard' := by
  intro w a v b s c t d
  have m := (Option.ite_none_right_eq_some.1 a).1.one (Option.ite_none_right_eq_some.1 b).1; have n := (Option.ite_none_right_eq_some.1 c).1.one (Option.ite_none_right_eq_some.1 d).1
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles
  have ten (J : Judge) : ∃ Z, J.layout.lineup = .ten Z ∧ ∀ P ∈ pair J.schedules J.layout, P.ends.toTerms = J.schedules.terms := by
    obtain ⟨-, -, k⟩ := Says.Judging.parts J.accepted; simp only [Says.Judging.allFaults, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq] at k
    have := k.1.1.2.1.1; revert this; rcases J.layout.lineup with _ | _ | Z | _ <;> rintro ⟨⟩; exact ⟨_, rfl, fun P m => ((flat_facts _ _ k.1.1.1).1.2.1.2.1 P m).1⟩
  obtain ⟨Z, z, x⟩ := ten one.judge; obtain ⟨Z', z', x'⟩ := ten other.judge
  obtain ⟨⟨c₁, r₁, t₁, -, o, l⟩, u⟩ := Layout.bytes_apart m.2.1; obtain ⟨⟨c₂, r₂, t₂, -, o', -⟩, u'⟩ := Layout.bytes_apart n.2.1
  simp only [Bool.false_eq_true, if_false, if_true] at o l u o' u'
  replace u := drawing_framed u
  have part := Option.some.inj (n.2.2 rfl); have said := Judge.partFixesTheSettings part
  have model := (Option.ite_none_right_eq_some.1 a).1.weighs (Option.ite_none_right_eq_some.1 b).1 _ rfl _ rfl
  rw [z, z'] at u; cases u; have u : one.judge.schedules.terms.toManner = other.judge.schedules.terms.toManner := (asked_inj u').1
  have e : w.1 = v.1 := Option.mem_unique (Cards.weights_fixed _ _ U f m.1 c₁ r₁ t₁ rfl _ _ ▸ (Proof.extractedAt _ U _ _).1 w a) ((Proof.extractedAt _ U _ _).1 v b)
  have e' : s.1 = t.1 := Option.mem_unique (Guarded.bare_extracted (S := one.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) (S' := other.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) n.1 c₂ r₂ t₂ (asked_inj u').2 (Eq.refl Word.point) rfl U f _ _ ▸ (Proof.extractedAt _ U _ _).2 s c) ((Proof.extractedAt _ U _ _).2 t d)
  have br : one.judge.layout.branch (p := p128) = other.judge.layout.branch := funext fun x => by rw [Layout.branch, l trivial]; rfl
  have terms rows : { one.judge.schedules.terms with rows } = { other.judge.schedules.terms with rows } := by
    simp only [pair, pairAt, Bridge.Setup.members, z, z'] at x x'; have a := x _ (.head _); have b := x' _ (.head _)
    have := (congrArg (·.vocabulary) a).symm.trans (congrArg (·.vocabulary) b :)
    have n := (Judge.Proof.unshut one.judge).trans (Judge.Proof.unshut other.judge).symm
    revert this u n; clear * -; obtain ⟨⟩ := one.judge.schedules.terms; obtain ⟨⟩ := other.judge.schedules.terms; simp +contextual
  refine ⟨⟨model, part, said, by simp only [Judge.tensors, Layout.at, tensors_only o, br, e], ?_⟩, by unfold Judge.asking Entry.Judge.asking Entry.Judge.renamed; rw [said, show one.judge.schedules.terms.start = _ from congrArg (·.start) (terms 0)], by unfold Judge.HasRoom Entry.Judge.within; rw [terms, said, show Says.Judging.ofText _ = Says.Judging.ofText _ from said], funext fun text => ?_⟩
  · simp only [Judge.asked, Layout.at, tensors_only o', pair, pairAt, Bridge.Setup.members, z, z', br, e, e', said, u]; rfl
  simp only [Judge.Objects, Layout.at, tensors_only o, tensors_only o', pair, pairAt, Bridge.Setup.members, z, z', br, e, e', said, u]
  rcases other.judge.layout.branch v.1 with _ | _ <;> exact propext ⟨by rintro ⟨_, ⟨⟩, h⟩ <;> exact ⟨_, rfl, h⟩, by rintro ⟨_, ⟨⟩, h⟩ <;> exact ⟨_, rfl, h⟩⟩
/-- **Under one commitment all judges name one model block.** -/
theorem anyJudge_oneModel (one other : PickedJudge) {commitment log} : ∀ weights ∈ one.weights commitment log, ∀ weights' ∈ other.weights commitment log, one.judge.modelPart = other.judge.modelPart :=
  fun _ a _ b => (Option.ite_none_right_eq_some.1 a).1.weighs (Option.ite_none_right_eq_some.1 b).1 _ rfl _ rfl
end
end KL.Final
