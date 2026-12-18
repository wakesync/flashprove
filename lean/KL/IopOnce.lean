-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopOnce.lean: oracle proofs whose one-time proofs have an index too, and our compiler for them. After KL/IopIndexed, whose limits hold. No protocol is named.
The word of such an index follows from no string. System and bit checks of the output are those of KL/PathsOuter. -/
import KL.IopIndexed
import KL.PathsOuter
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal Classical

/-! ## 1. The oracle proof -/

/-- **The index of a one-time proof.** The direct proof and the link compute the word; the keyed proof gets it as an oracle, with answers at the sample of a tag. -/
structure OnceIndex (Name : Type) where
  name : Name
  size : Iop.Size
  word : ℕ → Bytes
  answerLength : ℕ
  answers : Bytes → Bytes
  True : (sample answers : Bytes) → Prop
  direct : Tag → (linking : Bool) → List Bytes → (second : Bool) → (point answer : Bytes) → Iop.Verifier Name Bytes
  keyed : Tag → (answers : Bytes) → List Bytes → (second : Bool) → (point answer : Bytes) → Iop.Verifier Name Bytes
namespace OnceIndex
variable {N A : Type} [DecidableEq N] (J : OnceIndex N) (s : Iop.Scheme N A)
/-- The scheme with the direct proofs at a tag, and with the keyed proof. -/
def held (tag : Tag) : Iop.Scheme N A := { s with offline := J.direct tag false, link := J.direct tag true }
def under (tag : Tag) (answers : Bytes) : Iop.Scheme N A := { s with offline := J.keyed tag answers, link := J.direct tag true }
/-- **The keyed proof is the direct one**, once the true word answers its queries. -/
structure Inlines : Prop where
  apart : s.word.1 ≠ J.name
  sized : ∀ place, (J.word place).length = J.size.symbolLength
  answered : ∀ sample, J.True sample (J.answers sample)
  long : ∀ sample answers, J.True sample answers → answers.length = J.answerLength
  reads : ∀ tag answers string second point answer, ReadsAlone J.name J.size.symbols (J.keyed tag answers string second point answer) true
  same : ∀ tag answers string second point answer, J.True (IndexedIop.sample tag) answers → inlineIop J.name J.word (J.keyed tag answers string second point answer) = J.direct tag false string second point answer
/-- As Iop.Scheme.Ties, at every tag, for any word of the index's size at which the sample is good, and true answers. -/
def Ties (string : List Bytes) (errors : Bool → Bool → List ℝ≥0∞) (Parts : Oracle → Bytes → Prop) (tied : Option A → Bytes × Bytes → Oracle → Prop) : Prop := ∀ tag, ∃ Established : Oracle → Bytes → Bytes → Prop,
  ∀ word point answer (copies : ℕ → Oracle) second, s.word.2.Holds word → point.length = 32 → s.Separates word point → answer.length = s.answerLength → (∀ copy, s.copy.2.Holds (copies copy)) →
    let Tied index := index.length = s.indexLength → ∀ copy values, 1 ≤ copy → copy ≤ s.copies → s.fits index copy values → tied (s.decode point answer word) (index, values) (copies copy)
    (∀ answers own, J.size.Holds own → J.True (IndexedIop.sample tag) answers → Parts own (IndexedIop.sample tag) →
      (J.keyed tag answers string second point answer).Enforces (fun index => Established word point answer ∧ Tied index) [(s.word.1, word), (J.name, own)] (errors false second)) ∧
    (J.direct tag true string second point answer).Enforces (fun index => Established word point answer → Tied index) [(s.word.1, word)] (errors true second)
/-- The tree and frame of the index, and the first bytes of proof and link, which hold the tag. -/
structure Layout where
  rule : Iop.TreeRule
  frame : Bytes
  first : Tag → Bytes
variable (B : Iop.SchemeLayout N) (D : Layout)
/-- The key of a tag and seal, and the rounds of the verifier that holds the word. -/
def key (stamp : Tag × Bytes) : Once N := ⟨J.name, J.size.tree D.rule, stamp.2.take 32, D.first stamp.1, ((J.under s stamp.1 (stamp.2.drop 64)).dress B).rounds, (J.held s stamp.1).rounds B true⟩
def holding (tag : Tag) : Direct N := ⟨D.first tag, ((J.held s tag).dress B).rounds, (J.held s tag).rounds B true⟩
/-- The test of a seal, and the indexer, as for the batch's index. -/
def take (stamp : Tag × Bytes) : Check Unit := do
  let sample := (stamp.2.drop 32).take 32
  guard (64 ≤ stamp.2.length)
  let id ← idOf D.frame stamp.2
  let point ← sampleOf D.frame (stamp.2.take 32)
  guard (id = stamp.1.1.take 32 ∧ point = sample)
  guard (IndexedIop.sample stamp.1 = sample ∧ J.True sample (stamp.2.drop 64))
def make : DeterministicOracleAlgorithm (Paths.Indexed Tag) := do
  let tree ← Paths.treeOf (J.size.tree D.rule) J.word
  let sample ← sampleOf D.frame tree.root
  let sealed := tree.root ++ sample ++ J.answers sample
  let id ← idOf D.frame sealed
  pure ⟨⟨(id ++ sample).takeD 64 0, List.takeD_length ..⟩, sealed, J.word, tree⟩
end OnceIndex
namespace IndexedIop
variable {Mode W G V : Type} (X : IndexedIop Mode W G V)
/-- **The indexes of the one-time proofs** of model (false) and safeguard (true), where there are any. -/
abbrev Onces : Type := Bool → Option (OnceIndex X.Name)
variable {X} (O : X.Onces)
def Onces.Inlines : Prop := (∀ J ∈ O false, J.Inlines X.model) ∧ ∀ J ∈ O true, J.Inlines X.safeguard
/-- **Sound round by round**, beside the batch's proof: each sample is good but for errors.index, and the keyed one-time proofs tie what the direct ones tie. -/
structure Onces.RoundByRound {claim IsRight errors} (S : X.RoundByRound claim IsRight errors) where
  Parts : Bool → List Bytes → Oracle → Bytes → Prop
  index : ∀ guard, ∀ J ∈ O guard, ∀ string word, J.size.Holds word → chance (List.range 1) (fun point => ¬ Parts guard string word point.flatten) ≤ errors.index
  model : ∀ J ∈ O false, ∀ string, S.Good string → J.Ties X.model string errors.model (Parts false string) fun decoded data copy => ∃ weights ∈ decoded, S.Fixes string data copy weights
  safeguard : ∀ J ∈ O true, ∀ string, S.Good string → J.Ties X.safeguard string errors.safeguard (Parts true string) fun decoded data copy => S.FixesSafeguard string data copy decoded

/-! ## 2. The compiler -/

/-- The layouts of these indexes, and the length of the batch's seal, behind which their tags and seals are packed. -/
structure OnceLayout (Mode : Type) where
  side : Bool → OnceIndex.Layout
  own : Mode → ℕ
variable (L : X.Layout) (D : OnceLayout Mode) (U : ServiceTypes) (proof : U.Package → ProofFiles)
namespace Onces
def stampLength (guard : Bool) : ℕ := (O guard).elim 0 (128 + ·.answerLength)
def stampAt (n : ℕ) (guard : Bool) (sealed : Bytes) : Tag × Bytes := let own := (sealed.drop (n + bif guard then O.stampLength false else 0)).take (O.stampLength guard)
  (⟨own.takeD 64 0, List.takeD_length ..⟩, own.drop 64)
def keysAt (stamp : Bool → Tag × Bytes) : Option (Once X.Name) × Option (Once X.Name) :=
  ((O false).map (·.key X.model L.model (D.side false) (stamp false)), (O true).map (·.key X.safeguard L.safeguard (D.side true) (stamp true)))
def takeAt (guard : Bool) (stamp : Tag × Bytes) : Check Unit := (O guard).elim (pure ()) (·.take (D.side guard) stamp)
def makeAt (guard : Bool) : DeterministicOracleAlgorithm (Paths.Indexed Tag) := (O guard).elim (pure ⟨⟨List.replicate 64 0, List.length_replicate⟩, [], default, default⟩) (·.make (D.side guard))
def packed (made : Bool → Paths.Indexed Tag) (guard : Bool) : Bytes := (O guard).elim [] fun _ => (made guard).tag.1 ++ (made guard).sealed
/-- **The compiler's output.** -/
def outer : Outer (L.modes U proof) where
  inner := L.sealing U proof
  own mode sealed := sealed.take (D.own mode)
  once mode sealed := O.keysAt L D (O.stampAt (D.own mode) · sealed)
  take mode sealed := do
    guard (sealed.length = D.own mode + O.stampLength false + O.stampLength true)
    O.takeAt D false (O.stampAt (D.own mode) false sealed)
    O.takeAt D true (O.stampAt (D.own mode) true sealed)
  make := do
    let model ← O.makeAt D false
    let safeguard ← O.makeAt D true
    pure fun guard => bif guard then safeguard else model
  pack _ sealed made := sealed ++ O.packed made false ++ O.packed made true
  keys made := O.keysAt L D fun guard => ((made guard).tag, (made guard).sealed)
  direct made guard := bif guard then (O true).map (·.holding X.safeguard L.safeguard (D.side true) (made true).tag) else (O false).map (·.holding X.model L.model (D.side false) (made false).tag)
end Onces
end IndexedIop
end KL
