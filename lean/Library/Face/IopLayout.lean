-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/IopLayout.lean: what the compiler adds to an interactive oracle proof: trees, labels, files, the names of coins, proofs of work and salts;
and what it needs of a layout for soundness. The provers' part stands in Face/IopLayoutProver.
Limits: a layout goes by the number of the oracle, the toss and the query, not by their contents.
The clauses on regular rounds are read on the compiled rounds, at the credited errors. Frames, files and the form of prompts are free and may hold
values of a real hash function.
-/
import Face.Iop
import Face.Unsalted
import Face.LinkedProtocol

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Iop
open VerifiableInference Compiler

variable {Name α Secret Weights Safeguard Verdict : Type}

/-! ## 1. One proof -/

/-- How a leaf is hashed, and whether the lowest nodes stand over four leaves. -/
abbrev TreeRule : Type := LeafRule × Bool

def Size.tree (size : Size) (rule : TreeRule) : TreeShape := ⟨size.symbols, size.symbolLength, rule.1, rule.2⟩

/-- By number: the tree of an oracle; the bits of work before a toss and the names of its coins, if it has names; the mark of a query. -/
structure Layout where
  tree : ℕ → TreeRule
  work : ℕ → ℕ
  cells : ℕ → Option (ℕ → Cell)
  marked : ℕ → Bool

/-- The numbers are those of the next oracle, toss and query. -/
def Verifier.dress (layout : Layout) : Verifier Name α → ℕ → ℕ → ℕ → Rounds Name α
  | .accept result, _, _, _ => .accept result
  | .reject, _, _, _ => .reject
  | .message length next, i, j, k => .message length fun message => (next message).dress layout i j k
  | .oracle name size next, i, j, k => .oracle name (size.tree (layout.tree i)) (next.dress layout (i + 1) j k)
  | .toss count next, i, j, k =>
    let rest coins := (next coins).dress layout i (j + 1) k
    let toss : Rounds Name α := (layout.cells j).elim (.coins count rest) fun cell => .draw ((List.range count).map cell) rest
    if layout.work j = 0 then toss else .work (layout.work j) toss
  | .query names places next, i, j, k => .query names places (layout.marked k) fun found => (next found).dress layout i j (k + 1)

/-- The errors with the work credited. -/
def Layout.credit (layout : Layout) (errors : List ℝ≥0∞) : List ℝ≥0∞ := errors.mapIdx fun j error => error / 2 ^ layout.work j

/-! ## 2. A protocol -/

structure SchemeLayout (Name : Type) where
  (frame configuration : Bytes)
  publicFiles : List Bytes
  (label linkLabel sampleLabel : String)
  sampleFrame : Bytes
  sealName : Name
  sealTree : ℕ
  (word copy : TreeRule)
  proof : (linking second : Bool) → Layout

/-- The second option byte names the attempt. -/
def isSecond (options : Bytes) : Bool := options.getD 1 0 == 1

/-- The proof opens the seal and reads point and answer there. -/
def Scheme.rounds (scheme : Scheme Name Secret) (layout : SchemeLayout Name) (linking : Bool) (string : List Bytes) (options : Bytes) :
    Rounds Name Bytes := .query [layout.sealName] [0] false fun found =>
  let leaf := found.flatten.flatten
  (scheme.proof linking string (isSecond options) ((leaf.drop 32).take 32) (leaf.drop 64)).dress (layout.proof linking (isSecond options)) 0 0 0

/-- The first option byte of a setup is 0. -/
def Scheme.dress (scheme : Scheme Name Secret) (layout : SchemeLayout Name) : Committed Name Secret :=
  { layout, scheme with
    anchor := (scheme.word.1, scheme.word.2.tree layout.word)
    copy := (scheme.copy.1, scheme.copy.2.tree layout.copy)
    leaf := fun string secret randomness place => ([], scheme.encode string secret randomness place)
    answer := fun string secret randomness point => ([], scheme.answer string secret randomness point)
    rounds := fun string options => if options.getD 0 0 = 0 then scheme.rounds layout false string options else .reject
    linked := scheme.fits }

/-- The decoder on a word with its sample in front (Compiler.sampled). -/
def Scheme.extract (scheme : Scheme Name Secret) (sampled : Oracle) : Option Secret :=
  scheme.decode ((sampled.headD []).take 32) ((sampled.headD []).drop 32) sampled.tail

structure ProtocolLayout (Name : Type) where
  Proof : Type
  files : Proof → ProofFiles
  randomString : List Bytes
  (model safeguard : SchemeLayout Name)
  configuration : Bytes
  label : String
  /-- What a slot hashes of a prompt (PromptForm). -/
  head : List Token → Bytes
  text : List Token → List Token
  online : (options : Bytes) → Layout

variable (iop : Protocol Weights Safeguard Verdict) (layout : ProtocolLayout iop.Name)

abbrev Protocol.dress : Compiler.Protocol Weights Safeguard Verdict :=
  { layout, iop with
    model := iop.model.dress layout.model
    safeguard := iop.safeguard.map (·.dress layout.safeguard)
    prompts := ⟨iop.fixed, layout.head, layout.text⟩
    rounds := fun string options data data' => (iop.online string options data data').dress (layout.online options) 0 0 0 }

/-- **The compiler's input**: the proof system with its layout, and salts from a table beside the randomness. -/
abbrev Protocol.laidOut : Compiler.Protocol Weights Safeguard Verdict := (iop.dress layout).salted

/-- The verifiers of the links. -/
def Protocol.links : (iop.laidOut layout).Links :=
  ⟨⟨layout.model.linkLabel, iop.model.rounds layout.model true⟩,
    ⟨layout.safeguard.linkLabel, iop.safeguard.elim (fun _ _ => .reject) (·.rounds layout.safeguard true)⟩⟩

abbrev Protocol.laidOutWithLinks : LinkedProtocol Weights Safeguard Verdict := ⟨iop.laidOut layout, iop.links layout⟩

def Protocol.extractSafeguard (sampled : Oracle) : Option Safeguard := iop.safeguard.bind (·.extract sampled)

/-! ## 3. What the compiler needs of a layout -/

variable {iop}

def Layout.Distinct (layout : Layout) : Prop := ∀ j, ∀ cell ∈ layout.cells j, Function.Injective cell

/-- No oracle is sent or queried under the name. -/
def Verifier.Avoids (name : Name) : Verifier Name α → Prop
  | .accept _ | .reject => True
  | .message _ next | .toss _ next => ∀ move, (next move).Avoids name
  | .oracle own _ next => own ≠ name ∧ next.Avoids name
  | .query names _ next => name ∉ names ∧ ∀ found, (next found).Avoids name

def SchemeLayout.credit (layout : SchemeLayout Name) (errors : Bool → Bool → List ℝ≥0∞) (linking : Bool) (options : Bytes) : List ℝ≥0∞ :=
  (layout.proof linking (isSecond options)).credit (errors linking (isSecond options))

/-- The seal's name is the compiler's own, and trees, cells and labels are regular at the credited errors. -/
structure Scheme.Regular (scheme : Scheme Name Secret) (layout : SchemeLayout Name) (bound : ℝ≥0∞) (errors : Bool → Bool → List ℝ≥0∞) : Prop where
  sealName : layout.sealName ≠ scheme.word.1 ∧
    ∀ linking string second point answer, (scheme.proof linking string second point answer).Avoids layout.sealName
  cells : ∀ linking second, (layout.proof linking second).Distinct
  rounds : ∀ linking, ((scheme.dress layout).via ⟨layout.linkLabel, scheme.rounds layout true⟩ linking).Regular bound (layout.credit errors linking)

variable (iop) in
/-- For soundness: hash inputs can be told apart and parsed, and the credited errors stay within the bounds that the compiled error reads. -/
structure Protocol.Regular (errors : Errors) (bounds : Compiler.Errors) : Prop where
  pieces : layout.randomString.length = iop.stringLength ∧ layout.randomString.Nodup ∧ ∀ piece ∈ layout.randomString, piece.length ≤ 62
  model : iop.model.Regular layout.model bounds.round errors.model
  safeguard : ∀ scheme ∈ iop.safeguard, scheme.Regular layout.safeguard bounds.round errors.safeguard
  online : ∀ options, (layout.online options).Distinct ∧ ∀ string data data',
    ((iop.dress layout).rounds string options data data').Regular bounds.round ((layout.online options).credit (errors.online options)) 0 0
  string : errors.string ≤ bounds.string
  sample : errors.sample ≤ bounds.round
  total : ∀ a b c, (errors.sample + (layout.model.credit errors.model false a).sum) + (errors.sample + (layout.safeguard.credit errors.safeguard false b).sum) +
    ((layout.online c).credit (errors.online c)).sum ≤ bounds.total
  masks : ∃ short long, ∀ options, ∃ length ∈ [short, long], ∀ string data data' oracles,
    (iop.online string options data data').Enforces (iop.maskLength · = length) oracles []
  words : ∃ Fits, (iop.dress layout).prompts.Parses Fits ∧ ∀ textOnly outcome slot masks replyMask prompt output,
    iop.holds textOnly outcome slot masks replyMask prompt output → Fits prompt ∧
      ∀ word ∈ (layout.text prompt).length :: output.length :: layout.text prompt ++ output, word < 2 ^ 32
  label : layout.label.length < 2 ^ 32 ∧ ∀ letter ∈ layout.label.toList, letter.toNat < 256
  labels : (layout.label :: layout.model.label :: layout.model.sampleLabel ::
    iop.safeguard.toList.flatMap fun _ => [layout.safeguard.label, layout.safeguard.sampleLabel]).Nodup

variable (iop) in
/-- With links: their labels are apart too, and the total bounds the five proofs with four samples. -/
structure Protocol.RegularLinks (errors : Errors) (total : ℝ≥0∞) : Prop where
  labels : (layout.model.linkLabel :: layout.label :: layout.model.label :: layout.model.sampleLabel ::
    iop.safeguard.toList.flatMap fun _ => [layout.safeguard.label, layout.safeguard.sampleLabel, layout.safeguard.linkLabel]).Nodup
  sum : ∀ a a' b b' c, let part (layout : SchemeLayout _) own linking options := errors.sample + (layout.credit own linking options).sum
    part layout.model errors.model false a + part layout.model errors.model true a' +
      (iop.safeguard.elim 0 fun _ => part layout.safeguard errors.safeguard false b + part layout.safeguard errors.safeguard true b') +
      ((layout.online c).credit (errors.online c)).sum ≤ total

end FlashProve.Iop
