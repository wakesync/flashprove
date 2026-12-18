-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Requests
import Statements.Code.Schedule
import Statements.Protocol
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **One-time proofs.** A _one-time proof_ is a schedule (`Schedule`) with the numbers of two arrays, which are its result: a new point and the answer at it (`CommitmentFormat.answer`). -/
structure OneTimeProof where
  schedule : Schedule
  (points answers : ℕ)

/-! **Commitment formats.** A secret is committed as a matrix over $\mathbb{F}$ (`Scalar`). A _commitment format_ $S$ says how. It consists of the following.

The secret has given numbers of rows and columns, and it satisfies a given condition. The committed matrix has further entries, which are the committer's own: some columns in front of the secret, and spare rows below it. A given number of columns at the start are _skipped_ in answers.
The rows are encoded by a Reed–Solomon code (`CommitmentFormat.symbol`). The _word_ and the _copy_ are two such encodings, each with its own number of symbols. The commitment is to the word. The proofs of batches open the copy, which can be renewed. The word has a decoding _radius_, which no definition here reads and extractors are given.
There are two kinds of one-time proof, each with a first and a second attempt: one when the secret is committed, and the _link_ when the copy is renewed (`Encoding`). They start from public arrays (`Arrays`), which may depend on the random string $\Sigma$ (`Parameters`).
Two byte strings, the commit-key label and the proof label, are hashed with each one-time proof, and the first also with each commitment. The commit proof may have an index, which is given by its index label. -/
structure CommitmentFormat where
  (rows columns tails spareRows skipped : ℕ)
  IsSecret : Matrix (Fin rows) (Fin columns) Scalar → Prop
  (symbols copySymbols radius : ℕ)
  proof : (linking second : Bool) → OneTimeProof
  arrays : (string : List Bytes) → Arrays Scalar
  (label proofLabel : Bytes)
  index : Option Bytes

/-! **Secrets.** The _secrets_ of $S$ are the matrices that satisfy its condition. -/
abbrev CommitmentFormat.Secret (S : CommitmentFormat) : Type :=
  {secret : Matrix (Fin S.rows) (Fin S.columns) Scalar //
    S.IsSecret secret}

/-! **Padding.** _Padding_ gives the committer's own entries of a committed matrix, in row $r$ and column $k$, for each random string $\Sigma$. -/
abbrev Padding : Type := (string : List Bytes) → ℕ → ℕ → Scalar

/-! **The committed matrix.** Let $S$ be a commitment format (`CommitmentFormat`). The _committed matrix_ $M$ of a secret has the secret's entries, after the columns in front, and the padding at all other places. -/
def CommitmentFormat.matrix (S : CommitmentFormat) (secret : S.Secret)
    (padding : ℕ → ℕ → Scalar) (r k : ℕ) : Scalar :=
  if h : r < S.rows ∧ S.tails ≤ k ∧ k - S.tails < S.columns
  then secret.1 ⟨r, h.1⟩ ⟨k - S.tails, h.2.2⟩ else padding r k

/-! **Values of rows.** The _values_ of $M$ at $x \in \mathbb{F}$ are $\sum_k M_{rk} x^k$ for all rows $r$, written in $16$ bytes each. The sums may start at a later column than $0$. -/
def CommitmentFormat.values (S : CommitmentFormat)
    (M : ℕ → ℕ → Scalar) (x : Scalar) (first := 0) : Bytes :=
  (List.range (S.rows + S.spareRows)).flatMap fun r =>
    littleEndian 16
      (∑ k ∈ Finset.Ico first (S.tails + S.columns), M r k * x ^ k).val

/-! **Symbols of the word and the copy.** Symbol $i$ of the word, and of the copy, consists of the values of its matrix at point $i$ of the code (`codePoint`). -/
def CommitmentFormat.symbol (S : CommitmentFormat)
    (M : ℕ → ℕ → Scalar) (i : ℕ) : Bytes :=
  S.values M (codePoint i)

/-! **Answers.** In proofs, a _point_ $\alpha$ is a string of $32$ bytes, which gives two elements of $\mathbb{F}$, from $16$ bytes each (`number`). The _answer_ at $\alpha$ consists of the values of $M$ at both, without the skipped columns. -/
def CommitmentFormat.answer (S : CommitmentFormat)
    (M : ℕ → ℕ → Scalar) (point : Bytes) : Bytes :=
  S.values M (number (point.take 16) : ℕ) S.skipped ++
    S.values M (number (point.drop 16) : ℕ) S.skipped

/-! **Oracle formats of the word and the copy.** As oracles (`OracleFormat`), the word and the copy have symbols of $16$ bytes for each row. Their leaf rules are salted, with the numbers $1$ and $2$. -/
def CommitmentFormat.oracle (S : CommitmentFormat) (copy : Bool) :
    OracleFormat :=
  ⟨if copy then S.copySymbols else S.symbols,
    16 * (S.rows + S.spareRows), .salted (if copy then 2 else 1)⟩

/-! **Known points and answers.** A verifier that knows a point and the answer at it, for $n$ rows, holds them as arrays with the numbers $i$ and $j$. -/
def knownArrays (n i j : ℕ) (points answers : Bytes)
    (σ : Arrays Scalar) : Arrays Scalar :=
  Function.update (Function.update σ i (entriesOf 16 [1] points))
    j (entriesOf 16 [1, n - 1] answers)

/-! **The points as an array.** Array $0$ of every proof holds the points of the code (`codePoint`). -/
def withDomain (σ : Arrays Scalar) : Arrays Scalar :=
  Function.update σ 0
    (within [2 ^ 35 - 1] fun l => codePoint (l.headD 0))

/-! **The values of a matrix at points.** The _values_ of a matrix $M$ at points $x_i$ form the array with entry $\sum_k M(k, r)\, x_i^k$ at $(i, r)$. -/
def valuesAt (points columns rows : ℕ) (x M : List ℕ → Scalar) :
    List ℕ → Scalar :=
  within [points - 1, rows - 1] fun l =>
    ∑ k ∈ Finset.range columns, M (k :: l.tail) * x [l.headD 0] ^ k

/-! **The definitions of the index.** A schedule with an index begins with steps that define arrays, up to array $2^{24} + 3$. The validity checks demand that the last three define the matrix of the index as array $2^{24} + 1$, its values at the points of the code, and its values at the two points in array $2^{24}$. -/
def indexSteps : List Step → List Step
  | .define id parameters body :: steps =>
      .define id parameters body ::
        if id = 2 ^ 24 + 3 then [] else indexSteps steps
  | _ => []

/-! **Carrying out definitions.** Steps that define arrays are carried out in order (`Step.next`). -/
def Held.after (held : Held) (steps : List Step) : Held :=
  steps.foldl (fun held step => step.next 0 held []) held

/-! **The sizes of the index.** The two definitions before the last give the number $n$ of points, and the numbers $\ell$ of columns and $m$ of rows. -/
def Schedule.indexSizes (R : Schedule) : ℕ × ℕ × ℕ :=
  match (indexSteps R.steps).reverse with
  | _ :: .define _ [i, r] _ :: .define _ [k, _] _ :: _ =>
      (i.top + 1, k.top + 1, r.top + 1)
  | _ => 0

/-! **The index of a schedule.** The definitions of the index (`indexSteps`), carried out on given public arrays, give its matrix. Symbol $i$ of the word consists of the values of the matrix at point $i$ of the code (`valuesAt`, `withDomain`). An answer is true if its $32 m$ bytes spell the values at the two field elements of the point. -/
def Schedule.publicIndex (R : Schedule) (label : Bytes)
    (arrays : (string : List Bytes) → Arrays Scalar) : PublicIndex :=
  let (n, ℓ, m) := R.indexSizes
  let M string := (Held.after (withDomain (arrays string), 0)
    (indexSteps R.steps)).1 (2 ^ 24 + 1)
  let values string point :=
    valuesAt 2 ℓ m (entriesOf 16 [1] point) (M string)
  { format := ⟨n, 16 * m, .whole false⟩
    word string i := bytesOf 16 [m - 1] fun l =>
      valuesAt n ℓ m (withDomain 0 0) (M string) (i :: l)
    IsAnswer string point answer := answer.length = 32 * m ∧
      entriesOf 16 [1, m - 1] answer = values string point
    answer string point := bytesOf 16 [1, m - 1] (values string point)
    label }

/-! **Opening the index.** The step that defines array $2^{24} + 4$ by picking rows of array $2^{24} + 2$ is replaced by a query to the word of the index. -/
def Step.opening : Step → Step
  | .define id [a, r] [⟨c, [i], (.leaf choice, x) :: factors⟩] =>
    if id = 2 ^ 24 + 4
    then .query id (2 ^ 24 + 2) choice a.top i.top r.top
    else .define id [a, r] [⟨c, [i], (.leaf choice, x) :: factors⟩]
  | step => step

/-! **Running a schedule under a key.** _Under a key_, a schedule takes array $2^{24} + 3$ from the answer in the sample of the index, once the definitions of the index are carried out, and it opens the index (`Step.opening`). This verifier computes the whole index ("A. Limits in detail" of STATEMENTS.html). -/
def Schedule.runUnderKey (R : Schedule) (start : Held)
    (indexSample : Bytes) : Verifier Held :=
  let first := indexSteps R.steps
  let answer :=
    entriesOf 16 [1, R.indexSizes.2.2 - 1] (indexSample.drop 32)
  R.run ((R.steps.drop first.length).map (·.opening)) 0
    (Function.update (start.after first).1 (2 ^ 24 + 3) answer, 0)

/-! **Public arrays of a commitment format with the point of the index.** With an index, the point at the start of its sample replaces array $2^{24}$ among the public arrays. -/
def CommitmentFormat.arraysAt (S : CommitmentFormat)
    (string : List Bytes) (indexSample : Bytes) : Arrays Scalar :=
  if S.index.isSome then Function.update (S.arrays string)
    (2 ^ 24) (entriesOf 16 [1] indexSample)
  else S.arrays string

/-! **The initial arrays of a one-time proof.** A one-time proof of $S$ is given $\Sigma$, a point $\alpha$, the answer at $\alpha$, and the sample of the index. Its _initial arrays_ come from point and answer, in arrays $3$ and $2$, and from the public arrays of $S$ (`CommitmentFormat.arraysAt`). -/
def CommitmentFormat.start (S : CommitmentFormat)
    (string : List Bytes) (point answer indexSample : Bytes) : Held :=
  (withDomain (knownArrays (S.rows + S.spareRows) 3 2 point answer
    (S.arraysAt string indexSample)), 0)

/-! **The verifier of a one-time proof.** The _verifier of a one-time proof_ runs the schedule of this proof (`Schedule.run`) from the initial arrays (`CommitmentFormat.start`). A commit proof with an index runs under the key (`Schedule.runUnderKey`). -/
def CommitmentFormat.verifier (S : CommitmentFormat)
    (linking second : Bool) (string : List Bytes)
    (point answer indexSample : Bytes) : Verifier Held :=
  let R := (S.proof linking second).schedule
  let start := S.start string point answer indexSample
  if S.index.isSome ∧ ¬ linking then R.runUnderKey start indexSample
  else R.run R.steps 0 start

/-! **Changing a verifier's result.** A function can be applied to the result of an interactive verifier. -/
def Verifier.map {α β : Type} (f : α → β) : Verifier α → Verifier β
  | .accept result => .accept (f result)
  | .reject => .reject
  | .message length next => .message length fun m => (next m).map f
  | .oracle name format next => .oracle name format (next.map f)
  | .toss work count next => .toss work count fun c => (next c).map f
  | .query name places next =>
      .query name places fun found => (next found).map f

/-! **The copy's sample.** The result of a one-time proof is written as the _sample_ of the copy, which consists of the new point and the answer at it. -/
def CommitmentFormat.sample (S : CommitmentFormat)
    (linking second : Bool) (held : Held) : Bytes :=
  let proof := S.proof linking second
  bytesOf 16 [1] (held.1 proof.points) ++
    bytesOf 16 [1, S.rows + S.spareRows - 1] (held.1 proof.answers)

/-! **The encoding of a commitment format.** A commitment format $S$ (`CommitmentFormat`) gives an encoding (`Encoding`). Its randomness is the padding, its word and its answers are those of the committed matrix (`CommitmentFormat.symbol`), and its commit and link IOPs are the two kinds of one-time proof (`CommitmentFormat.verifier`), with their results written as samples. Its index is that of the first attempt of the commit proof (`Schedule.publicIndex`). -/
def CommitmentFormat.encoding (S : CommitmentFormat) :
    Encoding S.Secret :=
  let proof (linking second : Bool) (string : List Bytes)
      (point answer indexSample : Bytes) : Verifier Bytes :=
    (S.verifier linking second string point answer indexSample).map
      (S.sample linking second)
  { word := S.oracle false
    copy := S.oracle true
    EncodingRandomness := Padding
    encode := fun string secret padding =>
      S.symbol (S.matrix secret (padding string))
    answerLength := 32 * (S.rows + S.spareRows)
    honestOutOfDomainAnswer := fun string secret padding =>
      S.answer (S.matrix secret (padding string))
    offline := proof false
    link := proof true
    index := S.index.map fun label =>
      (S.proof false false).schedule.publicIndex label S.arrays
    label := S.label
    proofLabel := S.proofLabel }

end Statements
