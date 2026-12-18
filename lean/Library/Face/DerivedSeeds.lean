-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Not claimed. Face/DerivedSeeds.lean: a service whose draws are hashed from secret roots along a forest that grows in the run. General definitions; cards and limits: Face/Final/DerivedSeedsLaw. That a program derives so is not stated.
-/
import Face.Numbering
import Face.ServiceBudget

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference

/-- A hashed value: the number of its parent among the kept values, its label, and more that is hashed in, any function of the kept values. -/
structure SeedNode (Label : Type) where
  parent : ℕ
  label : Label
  beside : List BitString → BitString

/-- A root and an inner node are kept and serve only as parents; a leaf goes into one draw. -/
inductive SeedStep (Label : Type) : Type
  | root
  | inner (node : SeedNode Label)
  | leaf (node : SeedNode Label)

/-- What the service has done, without the kept values: calls, its questions and draws, the steps in the forest, questions for labels, and how each draw was made. -/
inductive SeedNote (Call Label : Type) : Type
  | call (call : Call)
  | asked (input : BitString) (answer : Digest)
  | drew (bound value : ℕ)
  | made (step : SeedStep Label)
  | askedForLabel (input : BitString) (answer : Digest)
  | read (bound leaves : ℕ)
  | fresh

/-- How one draw is made: after new roots, inner nodes and questions, it is read from leaves or stays a fresh draw. -/
inductive SeedRecipe (Label : Type) : Type
  | fresh
  | read (leaves : List (SeedNode Label))
  | root (next : SeedRecipe Label)
  | inner (node : SeedNode Label) (next : SeedRecipe Label)
  | ask (input : BitString) (next : Digest → SeedRecipe Label)

/-- The notes of a draw that is read from leaves. -/
def notesAfterRead {Call Label : Type} (bound value : ℕ) (leaves : List (SeedNode Label)) (notes : List (SeedNote Call Label)) : List (SeedNote Call Label) :=
  .drew bound value :: .read bound leaves.length :: ((leaves.map fun leaf => .made (.leaf leaf)).reverse ++ notes)

/-- The notes that a recipe can leave. -/
def RecipeLeaves {Call Label : Type} (bound : ℕ) (after : List (SeedNote Call Label)) : SeedRecipe Label → List (SeedNote Call Label) → Prop
  | .fresh, notes => ∃ value ≤ bound, after = .drew bound value :: .fresh :: notes
  | .read leaves, notes => ∃ value ≤ bound, after = notesAfterRead bound value leaves notes
  | .root next, notes => RecipeLeaves bound after next (.made .root :: notes)
  | .inner node next, notes => RecipeLeaves bound after next (.made (.inner node) :: notes)
  | .ask input next, notes => ∃ answer, RecipeLeaves bound after (next answer) (.askedForLabel input answer :: notes)

/-- The length of roots; the input that is hashed, which tells the parent's value and the label; digests as a number. -/
structure SeedLayout where
  Label : Type
  rootBits : ℕ
  input : BitString → Label → BitString → BitString
  tells : ∀ s l x s' l' x', s.length ∈ [rootBits, 256] → s'.length ∈ [rootBits, 256] → input s l x = input s' l' x' → s = s' ∧ l = l'
  number : ∀ count, (Fin count → Digest) ≃ Fin ((2 ^ 256) ^ count)

/-- **A derivation**: a layout, and a recipe for each draw from the notes so far (newest first) and the draw's bound. The term may hold weights and other secrets. -/
structure Derivation (Call : Type) extends SeedLayout where
  recipe : List (SeedNote Call Label) → ℕ → SeedRecipe Label

namespace Derivation
variable {Call α : Type} (D : Derivation Call)

abbrev Notes : Type := List (SeedNote Call D.Label)

def inputAt (kept : List BitString) (node : SeedNode D.Label) : BitString := D.input (kept.getD node.parent []) node.label (node.beside kept)

def hashAll (kept : List BitString) : (leaves : List (SeedNode D.Label)) → RandomizedOracleAlgorithm (Fin leaves.length → Digest)
  | [] => .done Fin.elim0
  | leaf :: rest => .query (D.inputAt kept leaf) fun first => (hashAll kept rest).bind fun others => .done (Fin.cons first others)

/-- The digests as a number, modulo the size of the range. -/
def valueOf (bound : ℕ) {count : ℕ} (digests : Fin count → Digest) : Fin (bound + 1) := Fin.ofNat _ (D.number count digests)

/-- One draw by a recipe. -/
def follow (bound : ℕ) : SeedRecipe D.Label → List BitString → D.Notes → RandomizedOracleAlgorithm (Fin (bound + 1) × List BitString × D.Notes)
  | .fresh, kept, notes => .sample bound fun value => .done (value, kept, .drew bound value :: .fresh :: notes)
  | .read leaves, kept, notes => (D.hashAll kept leaves).bind fun digests => .done (D.valueOf bound digests, kept, notesAfterRead bound (D.valueOf bound digests) leaves notes)
  | .root next, kept, notes => .sample (2 ^ D.rootBits - 1) fun root => follow bound next (kept ++ [(List.range D.rootBits).map root.val.testBit]) (.made .root :: notes)
  | .inner node next, kept, notes => .query (D.inputAt kept node) fun value => follow bound next (kept ++ [List.ofFn value]) (.made (.inner node) :: notes)
  | .ask input next, kept, notes => .query input fun answer => follow bound (next answer) kept (.askedForLabel input answer :: notes)

/-- The same algorithm with each draw made by its recipe. -/
def derive : RandomizedOracleAlgorithm α → List BitString → D.Notes → RandomizedOracleAlgorithm (α × List BitString × D.Notes)
  | .done result, kept, notes => .done (result, kept, notes)
  | .query input next, kept, notes => .query input fun answer => derive (next answer) kept (.asked input answer :: notes)
  | .sample bound next, kept, notes => (D.follow bound (D.recipe notes bound) kept notes).bind fun made => derive (next made.1) made.2.1 made.2.2

/-- The notes that can arise under any service: any calls, questions and bounds. -/
inductive Writes : D.Notes → Prop
  | start : Writes []
  | call {notes} (call) : Writes notes → Writes (.call call :: notes)
  | asked {notes} (input answer) : Writes notes → Writes (.asked input answer :: notes)
  | drew {notes after} (bound) : Writes notes → RecipeLeaves bound after (D.recipe notes bound) notes → Writes after
end Derivation

section
variable {Call Label : Type}
def SeedStep.node : SeedStep Label → Option (SeedNode Label)
  | .root => none
  | .inner node | .leaf node => some node
def SeedStep.isRoot : SeedStep Label → Bool
  | .root => true
  | _ => false
def SeedStep.isInner : SeedStep Label → Bool
  | .inner _ => true
  | _ => false

/-- Each parent is a value that was kept before. -/
def ParentsFirst : List (SeedStep Label) → Prop
  | [] => True
  | step :: before => (∀ node ∈ step.node, node.parent < before.countP (·.isRoot) + before.countP (·.isInner)) ∧ ParentsFirst before

/-- **No label is used twice**, under whatever parents. -/
def LabelsApart (steps : List (SeedStep Label)) : Prop := ((steps.filterMap (·.node)).map (·.label)).Nodup

/-- **No label is used twice under one parent**, and there are at most so many roots and inner nodes. -/
def SiblingsApart (roots inner : ℕ) (steps : List (SeedStep Label)) : Prop :=
  ((steps.filterMap (·.node)).map fun node => (node.parent, node.label)).Nodup ∧ steps.countP (·.isRoot) ≤ roots ∧ steps.countP (·.isInner) ≤ inner

namespace SeedNote
def step : SeedNote Call Label → Option (SeedStep Label)
  | .made step => some step
  | _ => none
def called : SeedNote Call Label → Option Call
  | .call what => some what
  | _ => none
def isForLabel : SeedNote Call Label → Bool
  | .askedForLabel .. => true
  | _ => false
/-- A root or a fresh draw: the two places where the derived service draws. -/
def isDraw : SeedNote Call Label → Bool
  | .made .root | .fresh => true
  | _ => false
/-- The share of numbers in the last, cut round of the range. -/
def bias : SeedNote Call Label → ℝ≥0∞
  | .read bound leaves => ((2 ^ 256) ^ leaves % (bound + 1) : ℕ) / ((2 ^ 256) ^ leaves : ℕ)
  | _ => 0
end SeedNote
end

/-- A batch with its requests, or an ask. -/
abbrev Interface.Call (I : Interface) : Type := I.Mode × List ClientRequest ⊕ ℕ × I.Ask

variable {I : Interface}

/-- **The service with its draws derived.** It keeps roots, inner nodes and notes for its whole life. -/
def Service.derived (service : Service I) (D : Derivation I.Call) : Service I where
  State := service.State × List BitString × D.Notes
  start := (D.derive service.start [] []).bind fun made => .done (made.1.1, made.1.2.1, made.1.2.2, made.2)
  batch state mode requests := (D.derive (service.batch state.1 mode requests) state.2.1 (.call (.inl (mode, requests)) :: state.2.2)).bind fun made => .done (made.1.1, made.1.2.1, made.1.2.2, made.2)
  part state batch ask := (D.derive (service.part state.1 batch ask) state.2.1 (.call (.inr (batch, ask)) :: state.2.2)).bind fun made => .done (made.1.1, made.1.2, made.2)

/-- **What is asked of a derivation**, of all notes with no more batches and asks than the limits allow: parents first, labels apart in the given sense, few questions for labels, little bias in all. -/
def Derivation.Keeps (D : Derivation I.Call) (limits : Limits I.Mode) (Apart : List (SeedStep D.Label) → Prop) (labelQueries : ℕ) (bias : ℝ≥0∞) : Prop :=
  ∀ notes, D.Writes notes → (notes.filterMap (·.called)).countP (·.isLeft) ≤ limits.batches → (notes.filterMap (·.called)).countP (·.isRight) ≤ limits.parts →
    ParentsFirst (notes.filterMap (·.step)) ∧ Apart (notes.filterMap (·.step)) ∧ notes.countP (·.isForLabel) ≤ labelQueries ∧ (notes.map (·.bias)).sum ≤ bias

/-- **At most one root**: no notes hold two roots or a fresh draw. A rule with no root, all draws 0, meets it; Keeps at a small bias bars that. -/
def Derivation.OneRoot {Call : Type} (D : Derivation Call) : Prop := ∀ notes, D.Writes notes → notes.countP (·.isDraw) ≤ 1 ∧ .fresh ∉ notes

/-- The questions of all parties in a run: the other parties', the service's own and those for labels; the hashes of nodes don't count. -/
def Limits.allQueries {Mode : Type} (limits : Limits Mode) (start batch part labelQueries : ℕ) : ℕ := limits.queries + start + limits.batches * batch + limits.parts * part + labelQueries

/-- The price where no label is used twice. -/
def apartError (rootBits queries : ℕ) : ℝ≥0∞ := queries / 2 ^ min rootBits 256

/-- The price where parents share labels. -/
def sharedError (rootBits queries roots inner : ℕ) : ℝ≥0∞ := (queries + roots + inner : ℕ) * (roots / 2 ^ rootBits + inner / 2 ^ 256)

/-- **The price of a derivation** at a service with these counts of questions: one of the two forms, with the bias. -/
def Derivation.Costs (D : Derivation I.Call) (limits : Limits I.Mode) (start batch part : ℕ) (price : ℝ≥0∞) : Prop :=
  ∃ labelQueries bias, let queries := limits.allQueries start batch part labelQueries
    (D.Keeps limits LabelsApart labelQueries bias ∧ apartError D.rootBits queries + bias ≤ price) ∨
    ∃ roots inner, D.Keeps limits (SiblingsApart roots inner) labelQueries bias ∧ sharedError D.rootBits queries roots inner + bias ≤ price

end VerifiableInference
