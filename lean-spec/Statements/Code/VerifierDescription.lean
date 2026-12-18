-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Scripts
import Statements.Code.Tensors
import Statements.Compiler
import KL.FinalOnceSystem
import KL.PathsSame
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Constrained models.** A _constrained model_ is a language model (`LanguageModel`) with conditions on the matrices of weights and of a safeguard. -/
structure ConstrainedModel where
  model : LanguageModel
  (IsWeights IsSafeguard : (List ℕ → Scalar) → Prop)

/-! **The constrained model of a length variant.** If the implementation lists exactly one function from weights to logits for a length variant (`KL.Final.PublicFiles.functions`), the constrained model has this function and the implementation's conditions on the two matrices (`KL.Final.PublicFiles.meaning`). Otherwise there is none. -/
def constrainedModelOf (F : KL.Final.PublicFiles) :
    Option ConstrainedModel :=
  match F.functions with
  | [P] => some ⟨⟨P.ends.vocabulary, P.ends.start, P.logits⟩,
      F.meaning.Format, F.meaning.Shaped⟩
  | _ => none

/-! **The implementation's secrets.** Let $f$ be a function of the weights and the safeguard of a length variant. At two matrices that are such weights and such a safeguard the value is that of $f$, and otherwise it is $0$. -/
def withSecrets (F : KL.Final.PublicFiles) (w g : List ℕ → Scalar)
    (f : F.Weights → F.Safeguard → ℕ) : ℕ :=
  if h : (KL.clip F.schedules.pair.shape w = w ∧ F.meaning.Format w) ∧
    KL.clip F.schedules.pair.bare g = g ∧ F.meaning.Shaped g
  then f ⟨w, h.1⟩ ⟨g, h.2⟩ else 0

/-! **The shape of a batch in the verifier description.** A length variant of a verifier description lists the numbers of a shape (`BatchShape`), and comes with a bit. If the bit is $1$ and the length variant gives $n \ne 0$, then $e_j$ is the greatest entry at $j$ of some lists in the length variant. Otherwise $n = 1$ and all $e_j$ are $0$. All slots serve clients, except that only the first half do if the bit is $1$ and the length variant gives $n = 0$. The number $0$ for the limit stands for none. -/
def batchShapeOf (T : KL.Klv.Papers) (shared : Bool) : BatchShape where
  slots := T.slots
  usableSlots := if shared ∧ T.spans = 0 then T.slots / 2 else T.slots
  track := if shared ∧ T.spans ≠ 0 then T.spans else 1
  positions := T.terms.rows
  earliest j := if shared ∧ T.spans ≠ 0
    then (T.lists.map (·.2.2.getD j 0)).foldr max 0 else 0
  tokens := T.terms.vocabulary
  firstToken := T.terms.start
  question := T.terms.question
  classifier := T.terms.prompted
  limit := if T.terms.shut = 0 then none else some T.terms.shut

/-! **The validity checks of verifier descriptions.** The _validity checks_ are conditions that the implementation defines, and that its programs test. A list of length variants _passes_ them if the following holds.

Informally, each step of a length variant's verifier is justified, its equations are the model's, and the errors add up to at most the stated bound (`KL.Final.PublicFiles.Accepted`, `KL.Final.PublicFiles.Listed`).
The scripts have the form that an index needs, and the index of batches reads no array that a batch layout fills. Length variants with the same index label have the same index.
Each length variant agrees with length variant $0$ (`KL.Final.Files.Alike`). -/
structure PassValidityChecks {last : ℕ}
    (F : Fin (last + 1) → KL.Final.PublicFiles) : Prop where
  accepted : ∀ i, (F i).Accepted
  listed : ∀ i, (F i).Listed
  formed : ∀ i, (F i).FormedOnce ∧ (F i).Unlisted ∧ ∀ j,
    (F i).schedules.indexFrame = (F j).schedules.indexFrame →
      (F i).SameIndex (F j)
  alike : ∀ i, (F i).toFiles.Alike (F 0).toFiles

/-! **Parsed verifier descriptions.** A _verifier description_, here always parsed and valid, is public data that determines the verifier. The prover reads it too. It consists of $1$ to $32$ parsed _length variants_, numbered from $0$. A length variant gives the shape of its batches (`BatchShape`), whose reach bounds the length of its texts. It comes with a bit that says how the shape is read (`batchShapeOf`), and possibly with _further settings_, which name the detectors and the revealed safeguard bits (`KL.Says.Further`) and are paired with a string.
The length variants pass the validity checks (`PassValidityChecks`), and have the same further settings, apart from the strings.
Each length variant has a byte string, the batch label, with which the batch header begins. These strings are distinct and have one length.
The verifier description comes with the constrained model that length variant $0$ gives under the map `models`, by default `constrainedModelOf`. -/
structure ParsedVerifierDescription (models := constrainedModelOf)
    extends ConstrainedModel where
  last : ℕ
  few : last < 32
  contents : Fin (last + 1) → KL.Final.Files
  settings : Fin (last + 1) → Option (KL.Says.Further × String)
  sharedSlots : ℕ → Bool
  valid : PassValidityChecks fun i : Fin (last + 1) =>
    ⟨contents i, settings i, sharedSlots i⟩
  sameSettings : ∀ i, (settings i).map (·.1) = (settings 0).map (·.1)
  apart : ∀ i j : Fin (last + 1),
    let a := (contents i).schedules.describe
    let b := (contents j).schedules.describe
    a.length = b.length ∧ (a = b → i = j)
  gives : models ⟨contents 0, settings 0, sharedSlots 0⟩ =
    some toConstrainedModel
  beyond : ∀ k, sharedSlots k = sharedSlots (k % (last + 1)) := by
    intro; rfl

/-! **A length variant with its settings.** Length variant $i$ is taken together with its further settings, its bit and the fact that it passes the validity checks. -/
abbrev ParsedVerifierDescription.variant {models}
    (verifierDescription : ParsedVerifierDescription models)
    (i : Fin (verifierDescription.last + 1)) : KL.Final.Setup :=
  ⟨⟨verifierDescription.contents i, verifierDescription.settings i,
      verifierDescription.sharedSlots i⟩,
    verifierDescription.valid.accepted i,
    verifierDescription.valid.listed i⟩

/-! **Verifier descriptions in the implementation's terms.** This is the verifier description in the implementation's type, which calls length variants _rooms_. -/
def ParsedVerifierDescription.rooms {models}
    (verifierDescription : ParsedVerifierDescription models) :
    KL.Final.Rooms verifierDescription.sharedSlots :=
  ⟨verifierDescription.last, verifierDescription.contents,
    verifierDescription.settings,
    verifierDescription.valid.accepted,
    verifierDescription.valid.listed,
    verifierDescription.few,
    fun i j same =>
      have ⟨length, apart⟩ := verifierDescription.apart i j
      apart (same.elim id (·.2.eq_of_length length)),
    verifierDescription.valid.alike,
    verifierDescription.sameSettings⟩

/-! **Parsed prover descriptions.** A _prover description_ for a verifier description (`ParsedVerifierDescription`) says, for each length variant, how the prover computes each array that it sends. Its entry for one length variant is called the prover description of that length variant. -/
abbrev ParsedProverDescription {models}
    (verifierDescription : ParsedVerifierDescription models) : Type :=
  Fin (verifierDescription.last + 1) → KL.Klv.Scrolls

/-! **Leaf rules of a verifier description.** The verifier description names a leaf rule (`LeafRule`) by a number: $1$ for whole symbols, $16$ for whole symbols in fours, $2$, $4$ or $8$ for so many parts, and any other for salts with the number $3$. -/
def leafRuleOf : ℕ → LeafRule
  | 1 => .whole false | 16 => .whole true
  | 2 => .parts 2 | 4 => .parts 4 | 8 => .parts 8
  | _ => .salted 3

/-! **The matrices of one toss.** Matrices of kinds that the arrays of a toss don't name are set to $0$. -/
def matricesFor (arrays : List (ℕ × ℕ × KL.Made))
    (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar) (kind : ℕ) :
    (ℕ → ℕ) → List ℕ → Scalar :=
  if ∃ a ∈ arrays, ∃ shape bound, a.2.2 = .matrix kind shape bound
  then matrix kind else 0

/-! **The schedule of a script.** The verifier description has a script (`Script.State.after`) for each attempt at each IOP. The script gives a schedule (`Schedule`), once matrices (`matricesOf`), the readers' arrays, a state to start from and numbers for the leaf rules are given.
The equations are the terms of the claims that are open in any branch after the last move (`Script.State`). Pending coins are ignored. The equations that name an array of the readers are the readers', and the others are the proof's.
The steps are the moves that toss, send a prover message or an oracle, or query, and those that define or compute an array that becomes shown. A toss keeps only the matrices that it draws (`matricesFor`). The oracles take the numbers of the leaf rules in turn, with $0$ where the list has ended. -/
def scheduleOf (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar)
    (unveilArrays : List ℕ) :
    List KL.Move → Script.State → (leafRules : List ℕ) → Schedule
  | [], z, _ =>
    let claims := z.branches.flatten.partition fun c =>
      ∀ i ∈ Script.arraysIn c.terms, i ∉ unveilArrays
    ⟨[], claims.1.map (·.terms), claims.2.map (·.terms)⟩
  | move :: script, z, rules =>
    let step : Option Step := match move with
      | .draw work counts arrays _ =>
          some (.draw work counts arrays (matricesFor arrays matrix))
      | .send i shape => some (.message i shape)
      | .commit i n entries =>
          some (.oracle i n entries (leafRuleOf (rules.headD 0)))
      | .query i name choice a b c =>
          some (.query i name choice a.top b.top c.top)
      | .define i v terms => if Script.arraysIn terms ⊆ z.shown
          then some (.define i v terms) else none
      | .ghost (.is i array) => if Script.Computable z.shown array
          then some (.compute i array) else none
      | _ => none
    let rest := scheduleOf matrix unveilArrays script (z.after move)
      (if move matches .commit .. then rules.tail else rules)
    { rest with steps := step.toList ++ rest.steps }

/-! **Listed arrays.** An array of a given shape (`within`) is _listed_ in one of three ways. A missing entry of a list, or a missing byte, counts as $0$.

- By its entries, in lexicographic order (`flatIndex`).
- By a number for each _line_, that is, for each choice of all indices but the last, in the same order. The line is the indicator of this number.
- By $4$ bytes for each line. Given consecutive bits of their number (`number`) form the number of the line. -/
def listedArray (shape : List ℕ) (listed : KL.Klv.Datum) :
    List ℕ → Scalar := within shape fun l =>
  let line := flatIndex shape.dropLast l
  let indicator (n : ℕ) : Scalar := if l.getLastD 0 = n then 1 else 0
  match listed with
  | .dense entries => (entries.getD (flatIndex shape l) 0 : ℤ)
  | .pick numbers => indicator (numbers.getD line 0)
  | .digit bytes low width => indicator <|
      number ((bytes.data.toList.drop (4 * line)).take 4) /
        2 ^ low % 2 ^ width

/-! **The public arrays of a verifier description.** For each IOP, the verifier description gives the numbers and shapes of the IOP's _public arrays_ (`Arrays`). All other arrays are $0$.
The verifier description cuts the random string into runs of given lengths (`numbersOf`), and names arrays that are drawn from a run (`drawnArray`). A public array that it so names is drawn in this way, except in the weights' one-time proofs.
Every other public array is as the verifier description lists it, or $0$ if it isn't listed. -/
def publicArraysOf (T : KL.Klv.Papers) (usesString : Bool)
    (shapes : List (ℕ × List ℕ)) (listed : List (ℕ × KL.Klv.Datum))
    (string : List Bytes) : Arrays Scalar := fun i =>
  (shapes.lookup i).elim 0 fun shape =>
    match usesString, T.index.made.lookup i with
    | true, some (run, kind) => drawnArray (matricesOf T.kinds)
        (numbersOf (T.index.labels.map (·.2)) string run) kind
    | _, _ => (listed.lookup i).elim 0 (listedArray shape)

/-! **A matrix as an array.** The verifier description reads a matrix as the array whose entry at $(k, r)$ is the one in row $r$ and column $k$, restricted to its shape (`within`). -/
def arrayOf {m n : ℕ} (M : Matrix (Fin m) (Fin n) Scalar) :
    List ℕ → Scalar :=
  within [n - 1, m - 1] fun l =>
    if h : l.getD 1 0 < m ∧ l.headD 0 < n then M ⟨_, h.1⟩ ⟨_, h.2⟩ else 0

/-! **The data for either secret.** A length variant lists data (`KL.Klv.Half`) for the weights and for the safeguard. -/
abbrev halfOf (T : KL.Klv.Papers) (ofSafeguard : Bool) : KL.Klv.Half :=
  bif ofSafeguard then T.guard else T.model

/-! **The commitment format of a secret in the verifier description.** A length variant of a verifier description and a condition on a secret give a commitment format (`CommitmentFormat`) for the weights or for the safeguard.
The verifier description lists how many rows and columns the committed matrix has, and how many of these are spare, in front or skipped. The weights have no spare rows. The verifier description lists the numbers of symbols of the word and, if it is another, of the copy, and the radius (`CommitmentFormat`).
The verifier description gives each one-time proof a script, and names the proof's arrays of points and answers. Where it gives none for the link, these are the commit proof's, and where it gives none for a second attempt, the first's. A proof's schedule is that of its script (`scheduleOf`, `Script.start`), with no readers' arrays, and with salts and the number $3$ as every leaf rule.
The verifier description gives the public arrays (`publicArraysOf`), the commit-key label and the proof label. The commit proof has an index, with a listed index label, if a code with admissible sizes is listed for it (`KL.Code.exact`). -/
def formatOf (T : KL.Klv.Papers) (ofSafeguard : Bool)
    (condition : (List ℕ → Scalar) → Prop) : CommitmentFormat :=
  let H := halfOf T ofSafeguard
  let spareRows := bif ofSafeguard then T.index.spare else 0
  let index := (H.part.near.filter (·.2.exact)).map fun _ => H.indexFrame
  { rows := H.rows - spareRows, spareRows
    columns := H.code.len - H.tail, tails := H.tail, skipped := H.code.skip
    IsSecret M := condition (arrayOf M)
    symbols := H.code.n, copySymbols := (H.longer.getD H.code).n
    radius := H.code.e
    proof linking second :=
      let named := if linking then H.links.getD H.ties else H.ties
      let proof := if second then named.2.getD named.1 else named.1
      ⟨scheduleOf (matricesOf T.kinds) [] proof.moves
        (Script.start H H.part index.isSome) [], proof.z, proof.ans⟩
    arrays := publicArraysOf T ofSafeguard H.part.data H.data
    label := H.frame, proofLabel := H.bound
    index }

/-! **The parameters of a length variant.** A length variant of a verifier description and a constrained model (`ConstrainedModel`) give parameters (`Parameters`) as follows.

The two commitment formats are those of the verifier description (`formatOf`), with the conditions of the constrained model.
The logits are those of the model at the tensors of the weights (`tensorsOf`), and the tokens and the first token are the model's. A text must have room in the reach of the length variant's shape (`batchShapeOf`).
The verifier description gives the highest temperature and a number, in which binary digit $c$ is $1$ if the score $c$ is permitted.
Slots and batch layouts are those of this shape (`BatchLayout`). The two strings for the batch header are the length variant's batch label and the bytes of the batch layout (`BatchLayout.bytes`).
The schedules are those of the batch's scripts (`scheduleOf`, `Script.batchStart`), where a second attempt without a script has the first's. The verifier description gives the numbers of the leaf rules, and if $99$ is among them, a second attempt takes those after the first $99$. The verifier description gives the public arrays (`publicArraysOf`). Each run of the random string has a prefix, and the name of its string $i$ is this prefix followed by $i$ in $8$ bytes. If the length variant's bit is $1$, the verifier description also names arrays with a row for each entry $a_k$ of the batch layout (`BatchLayout.entries`). This row is the indicator of $a_k$ or, if the verifier description says so, of $\max((k \bmod n) - a_k, 0)$, where a track has $n$ slots.
The verifier description gives the index label. The public arrays of the index are those of the batch, without the batch layout.
The verifier description gives the bound on safeguard bits and the shape of a mask, and lists the numbers of the readers' arrays, apart from the mask, which is array $7$. A client has its arrays (`BatchShape.clientArray`) at the listed numbers, in order, if its request is well formed for the length variant's shape. A reader of bits has their number in an array that the verifier description names, and marks its slot in the tenth of the list. -/
def parametersOf (F : KL.Final.PublicFiles) (N : ConstrainedModel) :
    Parameters :=
  let T := F.schedules
  let B := batchShapeOf T F.shared
  { weights := formatOf T false N.IsWeights
    safeguard := formatOf T true N.IsSafeguard
    logits secret := N.model.logits
      (tensorsOf (F.layout.laid.headD []) (arrayOf secret.1))
    tokens := N.model.tokens
    firstToken := N.model.firstToken
    longest := B.longestIn B.reach
    scores := {c | T.scores.testBit c}
    highestTemperature := T.hottest
    slots := B.slots
    BatchLayout := BatchLayout B
    Admitted p := p.Admits
    describe p := (T.describe, p.bytes)
    batch second := scheduleOf (matricesOf T.kinds)
      (7 :: T.part.own.map (·.1))
      (if second then T.moves.2.getD T.moves.1 else T.moves.1)
      (Script.batchStart T)
      (if second ∧ 99 ∈ T.cards
        then T.cards.drop (T.cards.idxOf 99 + 1) else T.cards)
    arrays p :=
      let placed : List (ℕ × KL.Klv.Datum) := if F.shared then
        T.lists.map fun (id, distance, _) => (id, .pick (p.entries.mapIdx
          fun k e => if distance then k % B.track - e else e).toArray)
        else []
      publicArraysOf T true T.part.data (placed ++ T.data)
    randomString := T.index.labels.flatMap fun (name, length) =>
      (List.range length).map (name ++ littleEndian 8 ·)
    index := some (T.indexFrame, publicArraysOf T true T.part.data T.data)
    unveilArrays := 7 :: T.part.own.map (·.1)
    clientArrays _ slot prompt output :=
      let r := request prompt output
      if B.WellFormedFor r then some fun i index => B.clientArray T.terms.marked
        slot r ((T.part.own.map (·.1)).idxOf i) index
      else none
    bitsArrays _ slot bits i index :=
      if i = T.told then bits
      else if (T.part.own.map (·.1)).idxOf i = 9 ∧ index.headD 0 = slot
      then 1 else 0
    bitsBound := T.verdicts
    maskShape := T.maskShape }

/-! **The parameters of a verifier description.** The parameters of a length variant of a verifier description (`ParsedVerifierDescription`) are those with the constrained model of the verifier description. -/
def ParsedVerifierDescription.parameters {models}
    (verifierDescription : ParsedVerifierDescription models)
    (i : Fin (verifierDescription.last + 1)) : Parameters :=
  parametersOf (verifierDescription.variant i)
    verifierDescription.toConstrainedModel

/-! **FlashProve's protocol.** Let $\Phi_0, \Phi_1, \dots$ be the parameters (`Parameters`, `parametersOf`) of the length variants of a verifier description (`ParsedVerifierDescription`). The _protocol_ (`HolographicProtocol`) of the verifier description is the following.

Weights and safeguards are the secrets of the commitment formats of $\Phi_0$ (`CommitmentFormat`). The next token is the one that the logits of the weights draw (`drawnToken`). Well-formed requests and valid outputs are those of $\Phi_0$ (`Parameters.ValidOutput`), with texts as long as any length variant allows.
The encodings (`CommitmentFormat.encoding`) and the random string are those of $\Phi_0$.
A batch layout is the number $i$ of a length variant with a batch layout of $\Phi_i$. Everything that concerns a batch is taken from this $\Phi_i$, also the allowed prompts (`Parameters.Allows`). In addition, a batch is admitted only if each request that is well formed for some length variant is well formed for length variant $i$.
The safeguard bits of a request are a number that meets the implementation's condition (`KL.Final.PublicFiles.IsVerdict`), and arbitrary if there is none. They are taken at length variant $i$ if it takes the request (`KL.Ends.Request.Valid`), and otherwise at one that does, if any. The bits at a slot are the revealed part of what the implementation computes for the batch (`KL.Final.PublicFiles.wholeVerdict`, `KL.Final.PublicFiles.shownAt`), or $0$ if it can't read the batch layout. Both are $0$ for matrices that aren't secrets of the length variant (`withSecrets`).
Each length variant has its index (`Parameters.publicIndex`). The online IOP has the verifier of a batch (`Parameters.verifier`). Its batch result is what this verifier holds.
A mask has $16$ bytes for each entry. Clients read the proof, and bits are read off its slots (`Parameters.acceptsSlot`, `Parameters.readBits`). -/
def ParsedVerifierDescription.iop {models}
    (verifierDescription : ParsedVerifierDescription models) :
    HolographicProtocol :=
  let Φ := verifierDescription.parameters
  let longest := Finset.univ.sup fun i => (Φ i).longest
  { Weights := (Φ 0).weights.Secret
    Safeguard := (Φ 0).safeguard.Secret
    nextToken w prompt :=
      some (drawnToken (Φ 0).tokens ((Φ 0).logits w) prompt)
    WellFormed := Parameters.WellFormed { Φ 0 with longest }
    ValidOutput := Parameters.ValidOutput { Φ 0 with longest }
    weights := (Φ 0).weights.encoding
    safeguard := (Φ 0).safeguard.encoding
    randomString := (Φ 0).randomString
    BatchLayout := Σ i, (Φ i).BatchLayout
    maxBatchSize p := (Φ p.1).slots
    describe p := (Φ p.1).describe p.2
    Admitted p requests := (Φ p.1).Admitted p.2 requests ∧
      ∀ r ∈ requests,
        { Φ 0 with longest }.WellFormed (0 :: r.prompt) r.output →
          (Φ p.1).WellFormed (0 :: r.prompt) r.output
    Allows p := (Φ p.1).Allows
    bits p w g prompt output :=
      let Takes i := (KL.Ends.request prompt output).Valid
        (verifierDescription.contents i).schedules.terms
      let i := if Takes p.1 then p.1 else Classical.epsilon Takes
      let F := (verifierDescription.variant i).toPublicFiles
      withSecrets F (arrayOf w.1) (arrayOf g.1) fun w g =>
        Classical.epsilon (F.IsVerdict w g prompt output)
    bitsAt p w g texts slot :=
      let F := (verifierDescription.variant p.1).toPublicFiles
      withSecrets F (arrayOf w.1) (arrayOf g.1) fun w g =>
        (F.readPlaces ⟨(BatchLayout.bytes p.2).toArray⟩).elim 0
          (F.shownAt slot <| F.wholeVerdict · w g texts slot)
    indices := (List.ofFn fun i => (Φ i).publicIndex).reduceOption
    indexOf p := p.1
    BatchResult := Held
    onlineBatch p := (Φ p.1).verifier p.2
    maskLength p := 16 * ((Φ p.1).maskShape.map (· + 1)).prod
    acceptsSlot p := (Φ p.1).acceptsSlot p.2
    readBits p := (Φ p.1).readBits p.2 }

/-! **Reading a batch layout.** A length variant's number and a byte string stand for the batch layout of this length variant that has these bytes (`BatchLayout.bytes`), if there is one (`chosen`). A length variant whose bit is $0$ has only one batch layout, and every string stands for it. -/
def ParsedVerifierDescription.readBatchLayout {models}
    (verifierDescription : ParsedVerifierDescription models)
    (batchLayout : Fin (verifierDescription.last + 1) × Bytes) :
    Option verifierDescription.iop.BatchLayout :=
  let (i, bytes) := batchLayout
  (chosen fun p : (verifierDescription.parameters i).BatchLayout =>
    verifierDescription.sharedSlots i → BatchLayout.bytes p = bytes).map
    (⟨i, ·⟩)

end Statements
