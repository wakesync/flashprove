-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JudgeTie.lean: a judge's files are kept only if they are tied to its spec; what klv policy reads of the whole spec. -/
import KL.DslTie
import KL.JudgeEntry
import KL.EvalOuter
namespace KL.Dsl
open KL.Klv KL.Bridge
/-- The spec in a served key's text. -/
def readServed (text : String) : Except String Spec := do
  let (spec, _) ← readKey text
  spec.outerOffered
  if spec.judging.isSome then throw "a block with a Judge alone is the spec of a judge's key" else pure spec
/-- Prompt and question of a judge, in the committed numbers. -/
def Spec.judgeIn (spec : Spec) (g : KL.Spec.Tensors) : Eval.JudgeValues := spec.judging.elim ⟨[], []⟩ fun (_, own) => let K : Eval.Shelf := ⟨spec.depth, 0, 1, own.question_length, spec.vocab⟩
  ⟨K.tokens (Eval.valuesIn 0 g) (3 + own.question_length) own.prompt_length, K.tokens (Eval.valuesIn 0 g) 2 own.question_length⟩
namespace Inputs
variable (x : Inputs) (T : Papers) (L : Setup) (text : String)
/-- The block names the model block of the text, which has no variants. -/
def judging : Prop := ∃ own ∈ Says.Judging.found (Says.Judging.part text), x.spec.judging = some own ∧ x.spec.proves = none ∧ x.spec.modelDigest.toOption.map hexOf = some own.2.model
def slotted : Prop := ((x.parameters.field "batching").isWord "whole" ∧ (x.key.field "length").number = T.terms.rows ∧ (x.key.field "slots").number = T.slots ∧ ∀ P ∈ pair T L, P.ends.body.probes + P.ends.spare = x.spec.depth + 1) ∧
  T.terms.vocabulary = x.read.vocab ∧ T.terms.start = x.read.start ∧ T.terms.rows ≤ x.read.context
instance : Decidable (x.judging text) := by unfold judging; infer_instance
instance : Decidable (x.slotted T L) := by unfold slotted; infer_instance
/-- **The tie of a judge's files.** Says.Judging.Named has the frames and the block's numbers. -/
structure Judges : Prop where
  whole : readKey text = .ok (x.spec, x.parameters, x.key)
  judging : x.judging text
  headed : x.headed T
  filed : x.filed
  checked : x.checked
  keyed : x.keyed
  seated : x.slotted T L
  walked : x.walked T L text
  /-- Prompt and question can be read off the committed rows, and the commitment has room for each member. -/
  readable : Blocks.readFaults ((Says.Judging.ofText text).up T) L = []
  holds : Cards.holdsAll T L
def judgeFault : Option String := let why (e : Except String Unit) (other : String) : String := match e with | .error why => why | .ok _ => other
  if ¬x.judging text then "the Judge names another model block" else if ¬x.headed T then "the commit texts begin otherwise, or a text of an index names its digest otherwise" else if ¬x.filed then "a file is missing, or hasn't the digest that names it" else if ¬x.checked then why (x.spec.check (readFiles x.data) x.parameters) "theta gives an angle too near a tie"
  else if ¬x.slotted T L then "other sizes in the files, or shared slots" else if ¬x.walked T L text then why (x.read.derives T L (Says.Further.ofText T L text "").fixes) "another theta"
  else if ¬Blocks.readFaults ((Says.Judging.ofText text).up T) L = [] then "the numbers aren't those of the committed rows" else if ¬Cards.holdsAll T L then "no room for all members" else if ¬x.keyed then "security isn't 128, cards isn't 8, or toy is set" else none
theorem judges {x : Inputs} {T L text} (whole : readKey text = .ok (x.spec, x.parameters, x.key)) (none : x.judgeFault T L text = none) : x.Judges T L text := by
  unfold judgeFault at none; dsimp only at none; split_ifs at none with a b c d f g h i e; exact ⟨whole, a, b, c, d, e, f, g, h, i⟩
end Inputs
/-- Why the pinned files aren't those of the judge's text. -/
def judgeFault (pin : ByteArray) (texts : Main.Sources) (text : String) (data : List String) : Option String := match readKey text with
  | .ok (spec, parameters, key) => Main.pinned "the texts can't be read" (fun T laid => Inputs.judgeFault ⟨spec, parameters, key, data, .none⟩ T (laidBy laid) text) pin texts
  | .error why => why
theorem judges_of {pin texts text data T} (none : judgeFault pin texts text data = none) (read : Main.papers texts = .ok (T, true)) : ∃ x : Inputs, (x.data = data ∧ x.given = .none) ∧ x.Judges T (laidBy (Main.laidOf texts)) text := by
  unfold judgeFault at none; split at none; swap; · cases none
  obtain ⟨-, _, r, e⟩ := (Main.pinned_eq ..).resolve_left (none.trans_ne nofun); cases read.symm.trans r
  replace none := e.symm.trans none; rename_i k
  exact ⟨_, ⟨rfl, rfl⟩, Inputs.judges k none⟩
end KL.Dsl
namespace KL.Entry
/-- **klv keep on a judge's texts.** -/
def Judge.keepSpecified (pin : ByteArray) (src : Main.Sources) (proofs : Run.Proofs) (once batch : List Bridge.Named) (text build : String) (data : List String) : Option ByteArray :=
  if Dsl.judgeFault pin src text data = none then keep pin src proofs once batch text build else none
/-- The names of a block's bits in the number that klv pair checks. Its highest bit, behind all blocks, marks a piece. -/
def wiredIn (block : Dsl.Constraints) : List String := block.shown.filter (fun x => x ≠ "flag" ∧ !(block.items.lookup x).any (·.isNode "Piece")) ++ block.shown.filter (· = "flag")
/-- A revealed bit by its name, from this number and the bits of the other proofs. -/
def bitNamed (spec : Dsl.Spec) (bits : ℕ) (others : String → Bool) (name : String) : Bool := if name ∈ spec.outerBits then others name else bits.testBit ((spec.inner.blocks.flatMap wiredIn).idxOf name)
/-- **klv policy**: a flag that names a Judge. -/
def policy (spec : Dsl.Spec) (bits : ℕ) (others : String → Bool) : Option Bool := spec.outerFlag.map (·.holds (bitNamed spec bits others))
end KL.Entry
