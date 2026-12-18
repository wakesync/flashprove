-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Such protocols have the same argument and the same games. -/
import Top.Games
import Statements.Code.ArgumentCalls
import Top.Same
noncomputable section
open scoped ENNReal Classical
namespace Readable.Top
open Statements
variable {D D' : Type}

inductive Like (I : KeyedIOP D) : KeyedIOP D' → Prop
  | mk (x : Twin I.iop) (provers) : Like I { I with iop := x.put, provers }
variable {I : KeyedIOP D} {J : KeyedIOP D'} (h : Like I J)
include h
theorem Like.under (y) : Like (I.under y) (J.under y) := by cases h with | mk x => exact .mk (I := I.under y) (x.under y) _
theorem Like.compiled {R} (read : RelationReader R) (s made e e') :
    (⟨J.compiled read s made, e, e'⟩ : Σ A : PreprocessingArgument R, A.Extractor) = ⟨I.compiled read s made, e, e'⟩ := by
  cases h with | mk x =>
  let f (a b) (c : DomainSeparators → I.iop.BatchLayout → IndexKey → _ → _ → ProofRequest → RequestProof → DeterministicAlgorithm Bool) : Σ A : PreprocessingArgument R, A.Extractor := ⟨{ I.compiled read s made with
    model := CommitmentScheme.onTensors a (read.model <| I.weights ·), constraints := CommitmentScheme.onTensors b (read.constraints <| I.safeguard ·)
    verify := fun (y, p, key) cm cm' r => c y p key cm cm' (read.request r) }, e, e'⟩
  have : f (x.weights.put.keyedScheme false I.iop.drawString) (x.safeguard.put.keyedScheme true I.iop.drawString) (fun y => (x.under y).put.verifyRequest) =
      f (I.iop.weights.keyedScheme false I.iop.drawString) (I.iop.safeguard.keyedScheme true I.iop.drawString) fun y => (I.iop.under y).verifyRequest := by
    simp only [Proofs.keyed, Twin.request]
  exact this
theorem Like.answer : J.answer = I.answer := by
  cases h with | mk x => funext; simp only [KeyedIOP.answer, x.all]; rfl
theorem Like.slots : J.answerWithSlots = I.answerWithSlots := by
  funext; simp only [KeyedIOP.answerWithSlots, h.answer]
  cases h with | mk x => simp only [x.slots]; rfl
theorem Like.keys : ∃ κ, J.iop.generateKeys = Option.map κ <$> I.iop.generateKeys := by cases h; exact ⟨id, by simp; rfl⟩
theorem Like.passes : (J.iop.weights.passes false J.iop.drawString = I.iop.weights.passes false I.iop.drawString ∧
    J.iop.safeguard.passes true J.iop.drawString = I.iop.safeguard.passes true I.iop.drawString) ∧
    ∀ p : Tensors → Prop, ((∃ w, p (J.weights w)) ↔ ∃ w, p (I.weights w)) ∧ ((∃ w, p (J.safeguard w)) ↔ ∃ w, p (I.safeguard w)) := by
  cases h with | mk x => exact ⟨by constructor <;> funext <;> simp only [Encoding.passes, Proofs.verify] <;> rfl, fun _ => ⟨.rfl, .rfl⟩⟩
theorem Like.opens : (∀ w ρ, ∃ v ρ', J.iop.drawString = I.iop.drawString ∧ (∀ s, J.iop.weights.commit false s w ρ = I.iop.weights.commit false s v ρ') ∧
    J.weights w = I.weights v) ∧ ∀ w ρ, ∃ v ρ', J.iop.drawString = I.iop.drawString ∧
      (∀ s, J.iop.safeguard.commit true s w ρ = I.iop.safeguard.commit true s v ρ') ∧ J.safeguard w = I.safeguard v := by
  cases h; constructor <;> exact fun w ρ => ⟨w, ρ, rfl, fun _ => rfl, rfl⟩
theorem Like.proof (x : J.iop.Proof) : ∃ y : I.iop.Proof, J.iop.indexOf x.layout = I.iop.indexOf y.layout ∧ x.strings = y.strings ∧
    (∀ a b r, J.iop.checkAll a b r x = I.iop.checkAll a b r y) ∧
    ∀ p : Tensors → Tensors → Prop, (∃ w g, p (J.weights w) (J.safeguard g)) ↔ ∃ w g, p (I.weights w) (I.safeguard g) := by
  cases h with | mk t => exact ⟨x, rfl, rfl, fun a b r => congrArg (· a b r x) t.all, fun _ => .rfl⟩

omit h in
theorem sound {K K' : ValidityChecker} {T : Translator K} {T' : Translator K'} {E E'}
    (π : SeparatedParameters K' T' → SeparatedParameters K T)
    (like : ∀ x, Like (π x).translated x.translated ∧ x.onTensors = (π x).onTensors ∧ x.shapes = (π x).shapes ∧
      T'.checkSeparators x.description x.separators = T.checkSeparators (π x).description (π x).separators)
    (h : BindsAndIsSound T E E') : BindsAndIsSound T' E E' := by
  obtain ⟨⟨a, a'⟩, b, b', c, d⟩ := h
  have made x : ∃ κ, x.checkedKeys = Option.map κ <$> (π x).checkedKeys := by
    obtain ⟨κ, e⟩ := (like x).1.keys
    refine ⟨κ, ?_⟩
    simp only [SeparatedParameters.checkedKeys, SeparatedParameters.separatorsPass, (like x).2.2, map_bind]
    refine bind_congr ?_
    rintro (_ | _); exacts [rfl, e]
  refine ⟨⟨fooled π made (fun x => ⟨(like x).1.passes.1.1, funext₂ fun C Q => congrArg Not (propext ((like x).1.passes.2 (· ∈ E C Q)).1)⟩) a,
    fooled π made (fun x => ⟨(like x).1.passes.1.2, funext₂ fun C Q => congrArg Not (propext ((like x).1.passes.2 (· ∈ E' C Q)).2)⟩) a'⟩,
    openings (fun x w ρ => let ⟨v, ρ', k⟩ := (like x).1.opens.1 w ρ; ⟨π x, v, ρ', congrFun (like x).2.2.2 0, k⟩) b,
    openings (fun x w ρ => let ⟨v, ρ', k⟩ := (like x).1.opens.2 w ρ; ⟨π x, v, ρ', congrFun (like x).2.2.2 0, k⟩) b', fun l => repeated ?_ (c l), d⟩
  rintro ⟨x, r, y, o⟩
  obtain ⟨z, i, s, all, some⟩ := (like x).1.proof y
  refine ⟨⟨π x, r, z, o⟩, fun C => ⟨?_, fun Q => ?_⟩⟩
  · simp only [AnyProof.accepted, (like x).2.2.2, i, s, all]
  · simp only [AnyProof.RequestHolds, (like x).2, i, s, some fun W G => W ∈ E C.1 Q ∧ G ∈ E' z.strings.safeguardCommitment Q ∧ (π x).onTensors.Holds W G r]
end Readable.Top
