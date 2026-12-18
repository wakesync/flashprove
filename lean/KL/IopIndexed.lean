-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopIndexed.lean: interactive oracle proofs with an index, and our compiler for them, which stands on the library's. No protocol is named.
Limits: those of Face/Iop hold. True is any property, and the compiled check tests it with every proof; no saving is stated.
RoundByRound holds for any word of the index's size; it doesn't name the true word, the answers or the direct verifier, and Parts is free.
A verifier that always rejects, a test that nothing passes or a constant decoder meet it; completeness, Inlines and the decoders' properties exclude them.
System and bit checks of the output are those of KL/PathsModes; the compiler gives key, test of the seal and indexer. -/
import KL.PathsSystem
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal Classical

/-! ## 1. The oracle proof -/

/-- **An oracle proof with an index.** A public word follows from the random string alone. The direct verifier computes it. The keyed verifier gets it as an oracle, with a sample of 32 bytes and answers at the sample.
A mode comes with a tag, whose last 32 bytes are the sample. -/
structure IndexedIop (Mode Weights Safeguard Verdict : Type) where
  (Name Outcome : Type)
  [names : DecidableEq Name]
  stringLength : ℕ
  model : Iop.Scheme Name Weights
  safeguard : Iop.Scheme Name Safeguard
  (slots masks verdictMasks : Mode → ℕ)
  /-- The direct verifier, by string, options and the data of both copies. -/
  online : Mode × Tag → List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Iop.Verifier Name Outcome
  holds : Mode × Tag → Outcome → ℕ → Bytes → List Token → List Token → Bool
  verdict : Mode × Tag → Outcome → ℕ → Bytes → Option Verdict
  /-- Name and size of the index. Modes may have indexes of their own. -/
  name : Name
  size : Mode → Iop.Size
  /-- **The indexer**: the word, and its answers at a sample. -/
  word : List Bytes → Mode → ℕ → Bytes
  answers : List Bytes → Mode → Bytes → Bytes
  /-- The test of answers; the compiled check runs it, and ours recomputes the index's rows. -/
  True : List Bytes → Mode → (sample answers : Bytes) → Prop
  /-- The keyed verifier, by the answers. It also queries the index. -/
  keyed : Mode × Tag → (answers : Bytes) → List Bytes → Bytes → Bytes × Bytes → Bytes × Bytes → Iop.Verifier Name Outcome
/-- The verifier sends no oracle of this name, and reads it alone, at distinct places below n, and never right after a message. -/
def ReadsAlone {Name α : Type} [DecidableEq Name] (name : Name) (n : ℕ) : Iop.Verifier Name α → Bool → Prop
  | .accept _, _ | .reject, _ => True
  | .message _ next, _ => ∀ m, ReadsAlone name n (next m) false
  | .oracle own _ next, _ => own ≠ name ∧ ReadsAlone name n next true
  | .toss _ next, _ => ∀ coins, ReadsAlone name n (next coins) true
  | .query names places next, clear => (if names = [name] then clear = true ∧ places.Nodup ∧ ∀ place ∈ places, place < n else name ∉ names) ∧ ∀ found, ReadsAlone name n (next found) true
namespace IndexedIop
variable {Mode W G V : Type} (X : IndexedIop Mode W G V)
attribute [instance] names
def sample (tag : Tag) : Bytes := tag.1.drop 32
/-- The family of direct proofs. Slots fix the tail of a prompt, and clients read no mask of the reply. -/
def direct : Iop.Family (Mode × Tag) W G V where
  Name := X.Name
  stringLength := X.stringLength
  model := X.model
  safeguard := some X.safeguard
  batch m := ⟨X.Outcome, X.slots m.1, List.tail, X.online m, fun _ => X.masks m.1, fun _ outcome slot masks _ => X.holds m outcome slot masks, X.verdictMasks m.1, X.verdict m⟩
/-- **The keyed verifier is the direct one**, once the true word answers its queries. So completeness and hiding are those of the direct family. -/
structure Inlines : Prop where
  apart : X.model.copy.1 ≠ X.name ∧ X.safeguard.copy.1 ≠ X.name
  sized : ∀ string mode place, (X.word string mode place).length = (X.size mode).symbolLength
  answered : ∀ string mode sample, X.True string mode sample (X.answers string mode sample)
  reads : ∀ m answers string options data data', ReadsAlone X.name (X.size m.1).symbols (X.keyed m answers string options data data') true
  same : ∀ m answers string options data data', X.True string m.1 (sample m.2) answers → inlineIop X.name (X.word string m.1) (X.keyed m answers string options data data') = X.online m string options data data'
structure Errors (Mode : Type) extends Iop.FamilyErrors (Mode × Tag) where
  index : ℝ≥0∞
variable (claim : Mode → W → List Token → List Token → Prop) (IsRight : Mode → W → G → List Token → List Token → V → Prop)
/-- A client's yes gives a right reply and a safeguard under which the slot's verdict is right. -/
def goal (m : Mode × Tag) (weights : W) (found : Option G) (outcome : X.Outcome) (slot : ℕ) (entry : Sealed) : Prop := ∀ prompt : List Token, prompt.tail = entry.prompt → X.holds m outcome slot entry.masks prompt entry.output →
  ∃ safeguard ∈ found, claim m.1 weights prompt entry.output ∧ ∀ v ∈ X.verdict m outcome slot entry.verdictMasks, IsRight m.1 weights safeguard prompt entry.output v
/-- **Sound round by round.** As Iop.Family.RoundByRound, for any word of the index's size: the sample is good (Parts) but for errors.index, and then, with true answers, the keyed verifier enforces the goal. -/
structure RoundByRound (errors : Errors Mode) where
  Good : List Bytes → Prop
  Fixes : List Bytes → Bytes × Bytes → Oracle → W → Prop
  FixesSafeguard : List Bytes → Bytes × Bytes → Oracle → Option G → Prop
  Parts : List Bytes → Mode → Oracle → Bytes → Prop
  string : chance (List.range X.stringLength) (¬ Good ·) ≤ errors.string
  sample : X.model.Samples errors.sample ∧ X.safeguard.Samples errors.sample
  model : ∀ string, Good string → X.model.Ties string errors.model fun decoded data copy => ∃ weights ∈ decoded, Fixes string data copy weights
  safeguard : ∀ string, Good string → X.safeguard.Ties string errors.safeguard fun decoded data copy => FixesSafeguard string data copy decoded
  index : ∀ string mode word, (X.size mode).Holds word → chance (List.range 1) (fun point => ¬ Parts string mode word point.flatten) ≤ errors.index
  online : ∀ m string, Good string → ∀ answers options data data' copy copy' word (entries : ℕ → Sealed), X.model.copy.2.Holds copy → X.safeguard.copy.2.Holds copy' → (X.size m.1).Holds word →
    X.True string m.1 (IndexedIop.sample m.2) answers → Parts string m.1 word (IndexedIop.sample m.2) → (X.keyed m answers string options data data').Enforces
      (fun outcome => ∀ weights found, Fixes string data copy weights → FixesSafeguard string data' copy' found → ∀ slot < X.slots m.1, X.goal claim IsRight m weights found outcome slot (entries slot))
      [(X.model.copy.1, copy), (X.safeguard.copy.1, copy'), (X.name, word)] (errors.online m options)

/-! ## 2. The compiler -/

/-- The layout of the direct family, and the tree and frames of the indexes. -/
structure Layout extends Iop.FamilyLayout (Mode × Tag) X.Name ProofFiles where
  rule : Iop.TreeRule
  frame : Mode → Bytes
variable {X} (L : X.Layout) (U : ServiceTypes) (proof : U.Package → ProofFiles)
namespace Layout
abbrev kinds : ServiceTypes := let _ := L; { U with Mode := Mode × Tag, Weights := W, Proof := ProofFiles, proof }
/-- The compiled direct family: commitments, links, provers and extractors are the library's. -/
abbrev modes : Modes (Mode × Tag) W G V := Iop.Family.modes (T := L.kinds U proof) X.direct L.toFamilyLayout
def shape (mode : Mode) : TreeShape := (X.size mode).tree L.rule
/-- A frame names one index. -/
def OneIndex : Prop := ∀ mode other, L.frame mode = L.frame other → X.size mode = X.size other ∧ ∀ string, X.word string mode = X.word string other ∧ X.answers string mode = X.answers string other
/-- **A seal** is root, sample and answers. The tag is its ID and sample, the sample is hashed from root and frame, and the answers are true. -/
def take (m : Mode × Tag) (sealed : Bytes) : Check Unit := do
  let sample := (sealed.drop 32).take 32
  guard (64 ≤ sealed.length)
  let id ← idOf (L.frame m.1) sealed
  let point ← sampleOf (L.frame m.1) (sealed.take 32)
  guard (id = m.2.1.take 32 ∧ point = sample)
  let string ← drawString L.randomString
  guard (IndexedIop.sample m.2 = sample ∧ X.True string m.1 sample (sealed.drop 64))
/-- **The indexer** commits to the word and answers at the hashed sample. -/
def make (mode : Mode) : DeterministicOracleAlgorithm (Paths.Indexed Tag) := do
  let string ← drawString L.randomString
  let tree ← Paths.treeOf (L.shape mode) (X.word string mode)
  let sample ← sampleOf (L.frame mode) tree.root
  let sealed := tree.root ++ sample ++ X.answers string mode sample
  let id ← idOf (L.frame mode) sealed
  pure ⟨⟨(id ++ sample).takeD 64 0, List.takeD_length ..⟩, sealed, X.word string mode, tree⟩
/-- The keyed verifier, laid out as the direct one, with the seal's root as one root more. -/
def key (m : Mode × Tag) (sealed : Bytes) : Key ((L.modes U proof).at m) :=
  ⟨X.name, L.shape m.1, sealed.take 32, fun string options data data' => (X.keyed m (sealed.drop 64) string options data data').dress ((L.batch m).online options) 0 0 0⟩
/-- **The compiler's output.** System, bit check and what the prover adds are those of KL/PathsModes. -/
def sealing : Sealing (L.modes U proof) := ⟨L.key U proof, L.take, L.make⟩
end Layout
end IndexedIop
end KL
