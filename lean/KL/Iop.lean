-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Iop.lean: a function, its programs, and the family of interactive oracle proofs with its layout that they make. -/
import KL.Argued
import KL.Door
import Face.IopCompile
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-- What a function says to one program: public data and a client's own leaves with their shapes, tables, laws, and the rules of each branch. -/
structure Part where
  data : List (ℕ × List ℕ)
  own : List (ℕ × List ℕ)
  tables : List Table
  laws : List Law
  rules : List Props
  /-- Rows and code of a one-time program's public index, if it has one. -/
  near : Option (ℕ × Code) := none
  door : Door := .shut
def Part.book (part : Part) : Book := ⟨part.tables, part.laws, part.data.map (·.1)⟩

/-- Public leaves of the index: points, rows, word, answers and opened columns; what the tree's word has beside the code word; and 0. -/
abbrev indexZ := 16777216
abbrev indexRows := 16777217
abbrev indexWord := 16777218
abbrev indexAns := 16777219
abbrev indexColumns := 16777220
abbrev indexErrors := 16777221
abbrev indexNought := 16777222
/-- This leaf is 0. -/
def nilFact (i a b : ℕ) : Fact := .implies [i] [] ⟨{}, ⟨[zero (leaf i [⟨a, 0⟩, ⟨b, 1⟩])], []⟩⟩

/-- A one-time program names the rows (the copy's tails, then the weights), their answers and the points. -/
structure Tie where
  moves : List Move
  (rows ans z : ℕ)
/-- All that the kernel reads. The weights lie in rows of one code behind tails; the bit names the attempt. -/
structure Programs where
  modulus : ℕ
  code : Code
  (rows tail slots classes : ℕ)
  maskShape : List ℕ
  (once batch : Part)
  certs : List Cert
  (offline link : Bool → Tie)
  online : Bool → List Move
  /-- By the number of a tree that a batch sends: its leaves have no salt and are hashed in 1, 2, 4 or 8 parts, or with 16 whole and in fours; otherwise they have a salt. Behind a 99 stand a second attempt's own. -/
  cards : List ℕ := []
  /-- The code of copies, if it isn't the master's. Its rows are as long. -/
  longer : Option Code := none
  /-- Free bytes that one-time proofs and links hash ahead of the frame. -/
  bound : Bytes := []

namespace Programs
variable (S : Programs)
def shape : List ℕ := [S.code.len - S.tail - 1, S.rows - 1]
/-- A one-time proof reads the master, a batch a copy. -/
def codeAt (batch : Bool) : Code := { (if batch then S.longer.getD S.code else S.code) with len := S.code.len, skip := S.code.skip }
def word (batch : Bool := true) : Word := ⟨given, givenAns, givenZ, S.rows, S.codeAt batch⟩
def part (batch : Bool) : Part := if batch then S.batch else S.once
def cfg (batch : Bool) : Config :=
  ⟨S.modulus, (S.part batch).book, if batch then mask :: S.batch.own.map (·.1) else [], if batch then S.slots * S.classes else 1, S.certs, 0, ([], [])⟩
/-- The weights are the rows of g past their tails. -/
def past (g : ℕ) : Claim := let c : Var := ⟨S.code.len - S.tail - 1, 0⟩; let r : Var := ⟨S.rows - 1, 1⟩
  equal (leaf wts [c, r]) [one (.leaf g, [shift S.tail c, var r])]
/-- A one-time program with an index starts with its points, errors and 0, and with what a key grants of them. -/
def near : Bool → Option (ℕ × Code) | true => none | false => S.once.near.filter (·.2.exact)
def lent (batch : Bool) : List (ℕ × List ℕ) := (S.near batch).elim [] fun q => [(indexZ, [1]), (indexErrors, [q.2.n - 1, q.1 - 1]), (indexNought, [q.2.len - 1, q.1 - 1])]
def granted : List Fact := (S.near false).elim [] fun q =>
  [.outside indexErrors indexZ q.1 q.2, .isValue indexNought ⟨indexErrors, indexNought, indexZ, q.1, q.2⟩, nilFact indexNought (q.2.len - 1) (q.1 - 1)]
@[simp] theorem lent_batch : S.lent true = [] := rfl
def start (batch : Bool) : State where
  now := 0
  fixed := [(dom, [2 ^ 35 - 1]), (given, [(S.codeAt batch).n - 1, S.rows - 1]), (givenAns, [1, S.rows - 1]), (givenZ, [1]), (givenVal, [S.code.len - 1, S.rows - 1]),
    (wts, S.shape), (copy, [(S.codeAt true).n - 1, S.rows - 1]), (mask, S.maskShape)] ++ S.lent batch ++ (S.part batch).data ++ (S.part batch).own
  shown := [dom, givenAns, givenZ] ++ (S.lent batch).map (·.1) ++ (S.part batch).book.base
  oracles := [given]
  known := ⟨[S.past givenVal], []⟩
  live := []
  sure := [.isValue givenVal (S.word batch)]
  lucky := .outside given givenZ S.rows (S.codeAt batch) :: if batch then [.tied S.word] else S.granted
  sides := (S.part batch).rules.map fun _ => ⟨{}, [{}]⟩
def last (batch : Bool) (ms : List Move) : State := (run (S.cfg batch) ms (S.start batch)).getD (S.start batch)
/-- The schedule runs to a final state, each of whose goals holds these claims and, if asked, the rules of a branch. -/
noncomputable def ends (batch : Bool) (ms : List Move) (more : Props) (rules : Bool) : Bool :=
  (run (S.cfg batch) ms (S.start batch)).any fun z => z.final (S.cfg batch) ∧ (∀ g ∈ z.goals, more.sub g ∧ (rules → ∃ R ∈ (S.part batch).rules, R.sub g)) ∧ Argues (S.cfg batch) ms (S.start batch)
/-- The tie's answers are those of its rows. -/
def answered (t : Tie) : Claim := KL.answered S.code.skip t.ans t.z t.rows ⟨1, 2⟩ ⟨S.rows - 1, 1⟩ ⟨S.code.len - 1, 0⟩
noncomputable def ties (t : Tie) (rules : Bool) : Bool := let z := S.last false t.moves
  S.ends false t.moves ⟨[S.past t.rows, S.answered t], []⟩ rules ∧
  .pinned t.rows copy t.z S.rows (S.codeAt true) ∈ z.lucky ∧ .outside copy t.z S.rows (S.codeAt true) ∈ z.lucky ∧ t.ans ∈ z.shown ∧ t.z ∈ z.shown
/-- Few slots, and answers read all weights. -/
abbrev sized : Prop := S.slots < 2 ^ 32 ∧ S.code.skip ≤ S.tail
/-- **The kernel's yes.** -/
noncomputable def accepts : Bool := (∀ b, (S.codeAt b).johnson) ∧ S.tail < S.code.len ∧ 0 < S.rows ∧ S.once.own = [] ∧ S.sized ∧ ∀ b : Bool,
  (S.start b).ids.Nodup ∧ (∀ R ∈ (S.part b).rules, R.names = []) ∧ S.ties (S.offline b) true ∧ S.ties (S.link b) false ∧
  S.ends true (S.online b) ⟨[], [.good S.word 0 S.rows]⟩ true
def tie (linking second : Bool) : Tie := if linking then S.link second else S.offline second
def tossesOf (batch : Bool) (ms : List Move) := tosses (S.cfg batch) ms (S.start batch)
def credited (batch : Bool) (ms : List Move) : List ℚ≥0 := (S.tossesOf batch ms).map fun q => q.2 / 2 ^ q.1
/-- The kernel's count, with work credited: every toss and the sample within round; samples, one-time proof, link and batch within total. -/
def within (round total : ℚ≥0) : Bool := let sample := errSample S.rows S.code
  ∀ a b c : Bool, let all := S.credited false (S.offline a).moves ++ S.credited false (S.link b).moves ++ S.credited true (S.online c)
    (∀ e ∈ sample :: all, e ≤ round) ∧ 2 * sample + all.sum ≤ total
noncomputable def errors : Iop.Errors :=
  ⟨0, up (errSample S.rows S.code), fun linking second => (S.tossesOf false (S.tie linking second).moves).map (up ·.2), fun _ _ => [],
    fun options => (S.tossesOf true (S.online (Iop.isSecond options))).map (up ·.2)⟩
end Programs

/-- The meaning of a function: data, what a client makes of its request, and what a yes claims. A mode is the public layout of a batch.
The first word of a prompt is the class of the score that is claimed. -/
structure System (p : ℕ) [Big p] extends Programs, Ground p where
  prime : modulus = p
  Mode : Type
  describe : Mode → Bytes
  onceData : Leaves (ZMod p)
  batchData : Mode → Leaves (ZMod p)
  inputs : Mode → (prompt output : List Token) → Option ((slot : ℕ) → Leaves (ZMod p))
  claim : Mode → (weights : List ℕ → ZMod p) → (prompt output : List Token) → Prop
  /-- Free bytes, such as sizes and one-time programs, that commitment, sample and one-time proofs hash. -/
  frame : Bytes := []

namespace System
variable {p : ℕ} [Big p] (S : System p)
def input (mode : S.Mode) (slot : ℕ) (prompt output : List Token) : Option (Leaves (ZMod p)) := (S.inputs mode prompt output).map (· slot)
def Weights : Type := {w : List ℕ → ZMod p // clip S.shape w = w ∧ S.Format w}
def OneSetting : Prop := S.once.book.OneSetting S.toGround S.onceData ∧ ∀ mode, S.batch.book.OneSetting S.toGround (S.batchData mode)
/-- **The function's second debt**: the rules of any branch force the format, and the claim. -/
def Forcing : Prop :=
  (∀ σ : Leaves (ZMod p), (∀ i ∈ S.once.book.base, σ i = S.onceData i) → ∀ R ∈ S.once.rules, R.Holds S.toGround σ 0 0 → S.Format (σ wts)) ∧
  ∀ mode slot prompt output mine (σ : Leaves (ZMod p)), slot < S.slots → S.input mode slot prompt output = some mine → (∀ i ∈ S.batch.book.base, σ i = S.batchData mode i) →
    (∀ q ∈ S.batch.own, σ q.1 = mine q.1) → S.Format (σ wts) → ∀ R ∈ S.batch.rules, R.Holds S.toGround σ 0 0 → S.claim mode (σ wts) prompt output

/-- Rows of a tail and a load, and their code words at points. -/
def _root_.KL.joined (tail len rows : ℕ) (τ w : List ℕ → ZMod p) : List ℕ → ZMod p := clip [len - 1, rows - 1] fun l =>
  if l.headD 0 < tail then τ l else w ((l.headD 0 - tail) :: l.tail)
def _root_.KL.encoded (count len rows : ℕ) (x w : List ℕ → ZMod p) : List ℕ → ZMod p := clip [count - 1, rows - 1] fun l =>
  evalF (fun c => w (c :: l.tail)) len (x [l.headD 0])
/-- The answers of rows at two points. -/
def _root_.KL.answersF (C : Code) (rows : ℕ) (z w : List ℕ → ZMod p) : List ℕ → ZMod p := clip [1, rows - 1] fun l =>
  pastF (fun c => w (c :: l.tail)) C.skip C.len (z [l.headD 0])
def rowsOf (τ w : List ℕ → ZMod p) := joined S.tail S.code.len S.rows τ w
def wordOf (τ w : List ℕ → ZMod p) (batch : Bool := true) := encoded (S.codeAt batch).n S.code.len S.rows (domLeaf S.toGround) (S.rowsOf τ w)
def payload (W : List ℕ → ZMod p) : List ℕ → ZMod p := clip S.shape fun l => W ((S.tail + l.headD 0) :: l.tail)
/-- The index's points are the last of the bytes that a one-time proof hashes ahead of the frame. -/
def points : List ℕ → ZMod p := readLeaf [1] (S.bound.drop (S.bound.length - 32))
def beyond (batch : Bool) (i : ℕ) : List ℕ → ZMod p := (S.near batch).elim 0 fun _ => if i = indexZ then S.points else 0
theorem beyond_eq (batch i) : S.beyond batch i = if i = indexZ ∧ (S.near batch).isSome then S.points else 0 := by unfold beyond; cases S.near batch <;> simp
@[simp] theorem beyond_batch (i) : S.beyond true i = 0 := rfl
/-- What the verifier holds at the start. -/
def seen (batch : Bool) (data : Leaves (ZMod p)) (z ans : List ℕ → ZMod p) : Leaves (ZMod p) := fun i =>
  if i = dom then domLeaf S.toGround else if i = givenAns then ans else if i = givenZ then z else if i ∈ (S.part batch).book.base then data i else S.beyond batch i
def index (t : Tie) (σ : Leaves (ZMod p)) : Bytes := writeLeaf [1] (σ t.z) ++ writeLeaf [1, S.rows - 1] (σ t.ans)
noncomputable def proofOnce (t : Tie) (point answer : Bytes) : Iop.Verifier ℕ Bytes := verifier (S.cfg false) S.toGround (fun σ _ => S.index t σ) t.moves (S.start false)
  (S.seen false S.onceData (samplePoints p point) (readLeaf [1, S.rows - 1] answer)) 0
def seenBatch (mode : S.Mode) (index : Bytes) := S.seen true (S.batchData mode) (readLeaf [1] index) (readLeaf [1, S.rows - 1] (index.drop 32))

open Classical in
noncomputable def scheme : Iop.Scheme ℕ S.Weights where
  word := (given, ⟨S.code.n, 16 * S.rows⟩)
  copy := (given, ⟨(S.codeAt true).n, 16 * S.rows⟩)
  Randomness := List ℕ → ZMod p
  encode _ w τ := column S.rows (S.wordOf τ w.1 false)
  answerLength := 32 * S.rows
  answer _ w τ point := writeLeaf [1, S.rows - 1] (answersF S.code S.rows (samplePoints p point) (S.rowsOf τ w.1))
  Separates word point := outsideF S.pt (oracleLeaf S.code.n S.rows word) (samplePoints p point) S.rows S.code
  decode point answer word :=
    let w := S.payload (valueF S.pt (oracleLeaf S.code.n S.rows word) (readLeaf [1, S.rows - 1] answer) (samplePoints p point) S.rows S.code)
    if h : clip S.shape w = w ∧ S.Format w then some ⟨w, h⟩ else none
  offline _ second := S.proofOnce (S.offline second)
  link _ second := S.proofOnce (S.link second)
  copies := 1
  indexLength := 32 + 32 * S.rows
  valuesLength := 0
  fits _ _ _ := true

abbrev Outcome (p : ℕ) : Type := Bool × Leaves (ZMod p) × Coins (ZMod p)
def wellFormed (prompt output : List Token) : Bool :=
  prompt ≠ [] ∧ prompt.headD 0 < S.classes ∧ ∀ word ∈ prompt.tail.length :: output.length :: prompt.tail ++ output, word < 2 ^ 32
/-- A client's check. -/
def holds (mode : S.Mode) (outcome : Outcome p) (slot : ℕ) (masks : Bytes) (prompt output : List Token) : Bool :=
  S.wellFormed prompt output ∧ (S.input mode slot prompt output).any fun mine =>
    ((S.last true (S.online outcome.1)).checks.filter (!·.shared (S.cfg true))).all
      (·.check (withOwn (S.cfg true) outcome.2.1 (update mine mask (readLeaf S.maskShape masks))) outcome.2.2)

noncomputable def family : Iop.Family S.Mode S.Weights Unit Unit where
  Name := ℕ
  stringLength := 0
  model := S.scheme
  safeguard := none
  batch mode :=
    { Outcome := Outcome p, slots := S.slots, fixed := List.tail
      online := fun _ options data _ => verifier (S.cfg true) S.toGround (fun σ ρ => (Iop.isSecond options, σ, ρ)) (S.online (Iop.isSecond options)) (S.start true)
        (S.seenBatch mode data.1) 0
      maskLength := fun _ => 16 * volume S.maskShape
      holds := fun _ outcome slot masks _ => S.holds mode outcome slot masks
      verdictMaskLength := 0, verdict := fun _ _ _ => none }

/-- Every leaf has a salt; work as the schedule says. -/
def layoutOf (batch : Bool) (ms : List Move) : Iop.Layout :=
  ⟨fun _ => (.salted 3 false, false), fun j => ((S.tossesOf batch ms).map (·.1)).getD j 0, fun _ => some .place, fun _ => false⟩
def _root_.KL.ruleOf : ℕ → LeafRule | 1 => .whole | 2 => .parts 2 | 4 => .parts 4 | 8 => .parts 8 | 16 => .whole | _ => .salted 3 false
abbrev _root_.KL.treeOf (c : ℕ) : LeafRule × Bool := (ruleOf c, c == 16)
def _root_.KL.cardsAt (cards : List ℕ) : Bool → List ℕ | false => cards | true => if 99 ∈ cards then cards.drop (cards.idxOf 99 + 1) else cards
def batchLayout (second : Bool) : Iop.Layout := { S.layoutOf true (S.online second) with tree := fun i => treeOf ((cardsAt S.cards second).getD i 0) }
def schemeLayout : Iop.SchemeLayout ℕ :=
  { frame := S.frame, configuration := S.bound ++ S.frame, publicFiles := [], label := "weights", linkLabel := "link", sampleLabel := "sample", sampleFrame := S.frame, sealName := dom, sealTree := 0
    word := (.salted 1 false, false), copy := (.salted 2 false, false), proof := fun linking second => S.layoutOf false (S.tie linking second).moves }
def layout : Iop.FamilyLayout S.Mode ℕ ProofFiles :=
  ⟨[], S.schemeLayout, S.schemeLayout, fun mode => ⟨id, S.describe mode, "batch", fun _ => [], List.tail, fun options => S.batchLayout (Iop.isSecond options)⟩⟩
/-- The types of a service on these weights, modes and files; the others are free. -/
abbrev types (T : ServiceTypes) (proof : T.Package → ProofFiles) : ServiceTypes := { T with Mode := S.Mode, Weights := S.Weights, Proof := ProofFiles, proof }
end System
end KL
