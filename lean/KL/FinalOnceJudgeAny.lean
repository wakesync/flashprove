-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceJudgeAny.lean: a served model and its judge under all keys, where the prover picks all public files and seals of both. After KL/FinalKeyedJudgeAny. -/
import KL.FinalKeyedJudgeAny
import KL.FinalOnceAny
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
namespace PickedJudge
variable (picked : PickedJudge)
def onceFrame (guard : Bool) : Bytes := bif guard then picked.schedules.guard.indexFrame else picked.schedules.model.indexFrame
def outer := picked.kernel.outer picked.onceFrame picked.batch.length picked.indexFrame picked.kernel.bareKinds id
def onceBitCheck : BitCheck := (picked.outer.bitCheck false).underRule endRule
def onceTie : DeterministicOracleAlgorithm Bool := Tie.onceTie picked.texts picked.schedules picked.judge.layout picked.judge.part picked.judge.statement picked.judge.modelPart
/-- As Judge.FormedOnce. -/
def FormedOnce : Prop := Guarded.Formed picked.kernel ∧ picked.kernel.FormedOnce ∧ ((∀ guard, picked.kernel.hasIndex guard) → picked.onceFrame false ≠ picked.onceFrame true) ∧ ∀ guard, picked.kernel.hasIndex guard → picked.onceFrame guard ≠ picked.indexFrame
end PickedJudge
namespace Once
/-- A judge whose schedules have the form that keys ask. -/
abbrev BringsJudge := {picked : PickedJudge // picked.FormedOnce}
/-- Four commitments: weights and safeguard of the served model, then the judge's. Each proof is of either and brings its files, tags and seals. -/
def bitCheckWithJudge : BitCheck (Commitment × Commitment × Commitment) where
  ClientFiles := bitCheckOfAnyFiles.ClientFiles ⊕ Σ picked : BringsJudge, picked.1.outer.Proof
  Shared := bitCheckOfAnyFiles.Shared ⊕ Σ picked : BringsJudge, picked.1.outer.Proof
  Evidence := List Bytes
  Reading := bitCheckOfAnyFiles.Reading ⊕ PickedJudge × Option (Option (Unit × ℕ))
  shared := .map bitCheckOfAnyFiles.shared fun files => ⟨files.1, files.1.1.onceBitCheck.shared files.2⟩
  slot := Sum.elim bitCheckOfAnyFiles.slot fun files => files.1.1.onceBitCheck.slot files.2
  check told prompt output
    | .inl files => bitCheckOfAnyFiles.check (told.1, told.2.1) prompt output files
    | .inr ⟨picked, proof⟩ => do pure ((← picked.1.onceTie) && (← picked.1.onceBitCheck.check (told.2.2.1, proof.2.2.1.safeguardCommitment) prompt output proof))
  read told
    | .inl shared, evidence => do pure (Option.map .inl ∘ (← bitCheckOfAnyFiles.read (told.1, told.2.1) shared evidence))
    | .inr ⟨picked, shared⟩, evidence => do
      let tied ← picked.1.onceTie
      let readings ← picked.1.onceBitCheck.read told.2.2 shared evidence
      pure fun slot => some (.inr (picked, if shared.2.2.1.safeguardCommitment = told.2.2.2 then some (if tied then readings slot else none) else none))
namespace Brought
open Counted
def either : Stool ⊕ BringsJudge → Final.Proof.Chair := Sum.elim chair fun x => Final.Proof.chair (.inr x.1)
@[reducible] def programs' : Stool ⊕ BringsJudge → Σ S : Guarded p128, S.Mode | .inl i => ⟨i.1.1.files.kernel, i.2⟩ | .inr x => ⟨x.1.kernel, ()⟩
theorem programs_eq : programs' = fun i => ⟨(either i).1.kernel, (either i).2⟩ := funext fun i => by cases i <;> rfl
theorem either_placed : ∀ i, Placed (either i)
  | .inl i => placed i
  | .inr x => have s := Keyed.Brought.either_seated (.inr ⟨x.1, x.2.1⟩); have k := x.2
    ⟨s, ⟨s.indexed.formed, ⟨fun g => by have := k.2.1.1 g; cases g <;> exact this, k.2.1.2⟩, fun a => k.2.2.1 fun g => by have := a g; cases g <;> exact this, fun g a => by have := k.2.2.2 g; cases g <;> exact this a⟩,
      fun g => by have := Tie.brief_of (tied_once x.1.judge.listed.2.1 g); cases g <;> exact this⟩
def gate : Stool ⊕ BringsJudge → DeterministicOracleAlgorithm Bool := Sum.elim (tie ·.1.1) (·.1.onceTie)
theorem gate_few : ∀ i, Few (gate i) 138 Any
  | .inl i => tie_few i.1.1
  | .inr x => Tie.onceTie_few ((Final.Proof.chair (.inr x.1)).1.taken.2.1 2 (by decide)) (tied_few x.1.judge.listed.2.1 :) fun g => by have := Tie.brief_of (tied_once x.1.judge.listed.2.1 g); cases g <;> exact this
theorem gate_inl (i t s) : gate (seat programs' (.inl i) t s).1.1 = tie i.1.1 := rfl
theorem gate_inr (x t s) : gate (seat programs' (.inr x) t s).1.1 = x.1.onceTie := rfl
theorem gate_opens (q : Seat (Stool ⊕ BringsJudge)) (h H) (a : Logged h H (Compiler.asks h (gate q.1.1))) (b : (gate q.1.1).evaluate h = true) (k) : Known either q k H := by
  obtain ⟨⟨i | x, t⟩, y⟩ := q
  · exact opens (f := either) (q := ((.inl i, t), y)) (part := i.1.1.part) (statement := i.1.1.statement) (model := i.1.1.modelPart) a b k
  · exact opens (f := either) (q := ((.inr x, t), y)) (part := some x.1.judge.part) (statement := some x.1.judge.statement) (model := some x.1.judge.modelPart) a b k
theorem shared_eq (x : BringsJudge) (π) : x.1.onceBitCheck.shared π = (π.1, π.2.1, { π.2.2.1 with client := [] }, π.2.2.2) := rfl
theorem extractedL (i : Stool) (t y) {c log} : let M := member either programs' (seat programs' (.inl i) t y); (∀ {w}, w ∈ M.model.extractor M.extract c log → w ∈ i.1.1.files.extractor c log) ∧
    (∀ {s}, s ∈ M.guard.extractor M.extract' c log → s ∈ i.1.1.files.safeguardExtractor c log) ∧ ∀ {w p o}, M.claim w p o → i.1.1.files.ValidOutput w p o :=
  have k := extractors (f := either) (P := programs') (seat programs' (.inl i) t y)
  ⟨fun a => (congrFun₂ k.1 c log).symm.trans a, fun a => (congrFun₂ k.2 c log).symm.trans a, (Final.Proof.renamed i.1.1).2 _ i.2 _ _⟩
theorem extractedAt (x : BringsJudge) (t y) {c log} : let M := member either programs' ((.inr x, t), y); (∀ {w}, w ∈ M.model.extractor M.extract c log → w ∈ Iop.Family.extractor (T := x.1.types) x.1.kernel.strings x.1.kernel.spun c log) ∧
    ∀ {s}, s ∈ M.guard.extractor M.extract' c log → s ∈ Iop.Family.safeguardExtractor (T := x.1.types) x.1.kernel.strings x.1.kernel.spun c log :=
  have k := extractors (f := either) (P := programs') ((.inr x, t), y)
  ⟨fun a => (congrFun₂ k.1 c log).symm.trans a, fun a => (congrFun₂ k.2 c log).symm.trans a⟩
theorem extractedR (x : BringsJudge) (t y) {c log} : let M := member either programs' (seat programs' (.inr x) t y); (∀ {w}, w ∈ M.model.extractor M.extract c log → w ∈ Iop.Family.extractor (T := x.1.types) x.1.kernel.strings x.1.kernel.spun c log) ∧
    ∀ {s}, s ∈ M.guard.extractor M.extract' c log → s ∈ Iop.Family.safeguardExtractor (T := x.1.types) x.1.kernel.strings x.1.kernel.spun c log := extractedAt x _ _
end Brought
end Once
end
end KL.Final
