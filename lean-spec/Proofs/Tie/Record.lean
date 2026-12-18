-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Placements
import Statements.SpecOnTensors
import KL.DslHolds
import Proofs.Earlier.Integers
import Proofs.Earlier.Protocol
import Proofs.Earlier.SoundOnRequests

/-! What a spec says on the wire, as a record. -/

noncomputable section
open scoped Classical
namespace Proofs.Tie
open Statements KL

structure Record where
  tokens : ℕ
  firstToken : Option Token
  (IsModel AreConstraints : Tensors → Prop)
  scores : List ℕ
  Permits : ProofRequest → Prop
  WellFormed : ProofRequest → (length : ℕ) → Prop
  HasScore : Tensors → ProofRequest → Prop
  bits : (W G : Tensors) → ProofRequest → ℕ
  bitCount : ℕ
  (promptLength longestInput : ℕ)
  Objects : (W G : Tensors) → List Token → Prop

def Record.MeetsScore (s : Record) (W : Tensors) (r : ProofRequest) : Prop :=
  let x := request (r.score :: r.prompt) r.output
  s.Permits r ∧ s.WellFormed r x.text.length ∧ s.HasScore W r

def Record.IsValid (s : Record) (W G : Tensors) (r : ProofRequest) : Prop :=
  s.MeetsScore W r ∧ r.bits = s.bits W G r

def _root_.Statements.ProofRequest.decoded (r : ProofRequest) : Eval.Request :=
  let x := request (r.score :: r.prompt) r.output
  ⟨r.prompt.drop 9, r.output, x.seed, x.temperature,
    [0, 4, 8, 16, 32, 64][r.score % 7]?, [0, 1][r.score / 7 % 3]?,
    r.score / 21 % 2 = 1⟩

def _root_.Statements.bitsAsNumber (blocks : List Eval.ConstraintSet) (R : Eval.Run)
    (r : Eval.Request) : ℕ :=
  let digits (B : Eval.ConstraintSet) := let l := B.revealed R r
    (l.filter (fun y => y.1 ≠ "flag" ∧
      !(B.items.lookup y.1).any (· matches .piece)) ++
      l.filter (·.1 = "flag")).map (·.2)
  Nat.ofDigits 2 ((blocks.flatMap digits ++
    [decide (r.seed = 2 ^ 256 - 1)]).map (·.toNat))

def _root_.Statements.Spec.record (s : Statements.Spec) (read : TensorReaders) :
    Record :=
  let text := s.resolvedText
  let run W := Eval.eval text (read.model text W)
  let judge := s.judging.map (·.2)
  let IsRule (D : Eval.Scored) :=
    ∃ B ∈ text.blocks, ∃ name, (name, D.written) ∈ B.items
  let Permits (r : ProofRequest) := r.score < 42 ∧
    (∀ D, IsRule D → D.Permits r.decoded) ∧
    ((¬ ∃ D, IsRule D) → r.score = 20 ∧ r.decoded.temperature = 0)
  let added := ((KL.Dsl.Spec.blocksIn text 0).map (·.addedTokens)).sum
  { tokens := text.vocab
    firstToken := judge.elim text.start (·.start_token)
    IsModel W := Eval.IsMember text (read.model text W)
    AreConstraints G := match judge with
      | some J => (read.judge s.toSpec G).IsMember J text
      | none => List.Forall₂ (Eval.ConstraintSet.IsMember text)
          (KL.Dsl.Spec.blocksIn text G) text.blocks
    scores := (List.range 42).filter fun c => Permits ⟨[], [], c, 0⟩
    Permits
    WellFormed r length := let x := r.decoded
      (∀ u ∈ r.prompt, u < 2 ^ 32) ∧ x.temperature ≤ 320 ∧
      x.prompt ≠ [] ∧ x.reply ≠ [] ∧ (∀ u ∈ x.text, u < text.vocab) ∧
      (∀ u ∈ text.start, x.prompt.head? = some u) ∧ x.text.length ≤ length
    HasScore W r := r.score < 42 ∧
      r.decoded.WellFormed (run W) text.start added ∧
      (∀ D, IsRule D → D.IsMet (run W) r.decoded) ∧
      ((¬ ∃ D, IsRule D) → r.score = 20)
    bits W G r := bitsAsNumber (KL.Dsl.Spec.blocksIn text G) (run W) r.decoded
    bitCount := (text.blocks.map (·.reveal.length)).sum + 1
    promptLength := judge.elim 0 (·.prompt_length)
    longestInput := judge.elim 0 fun J => J.max_input - J.question_length
    Objects W G x := let A := read.judge s.toSpec G
      (run W).greedy (A.prompt ++ x ++ A.question) ≠ judge.elim 0 (·.expect) }

end Proofs.Tie
