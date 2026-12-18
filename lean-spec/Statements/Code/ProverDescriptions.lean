-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.ChosenArrays
import Statements.Code.ProverPrograms
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Equations in verifier descriptions and prover descriptions.** An _equation_ of a verifier description or a prover description consists of terms and a cube of coin vectors. It _holds_ for arrays $\sigma$ if the sum over the cube (`sumOverCube`) is $0$ for all coins and at every assignment $e$ with $e(v) \le \mathrm{top}(v)$. -/
def Vanishes (σ : Arrays Scalar) (equation : KL.Claim) : Prop :=
  ∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) → ∀ κ,
    sumOverCube σ equation.terms e equation.pending κ = 0

/-! **Multiplicities for a lookup.** Let $f_i(l)$ be a value for each array number $i$ and index $l$. Let _parts_ be pairs of an array number $i$ and a shape, and let $j$ be the number of a lookup table. The _multiplicity_ of $v$ under an index $l$ is the number of parts and indices $l'$ within their shapes with $f_i(l, l') = f_j(v)$. It is $0$ instead if $f_j(u) = f_j(v)$ for some $u < v$. -/
def multiplicities {α : Type} (f : ℕ → List ℕ → α)
    (parts : List (ℕ × List ℕ)) (j : ℕ) (l : List ℕ) (v : ℕ) : ℕ :=
  if ∃ u < v, f j [u] = f j [v] then 0 else
    (parts.flatMap fun (i, shape) => (indicesWithin shape).map fun l' =>
      f i (l ++ l')).countP (· = f j [v])

/-! **Determined arrays.** A prover description names the following arrays (`KL.Ghost`), which depend only on the arrays $\sigma$ that the prover holds. Each is $0$ outside its shape.

`hot`: $1$ at $(l, v)$ if $\sigma_a(l) = v$, and $0$ otherwise. `below`: $126$ bits of each entry $n$ of $\sigma_a$ if $n < 2^{125}$, and otherwise those of $n - \sigma_i(0) + 2^{126}$.
`carries`: the carries when the integers in $\sigma_a$ are added as digits to base $256$. `quotient`: the signed digits to base $2^{64}$ of $\lfloor \zeta / m \rfloor$, where $\zeta$ is the value of terms over the rationals (`integerView`) and $m$ is the odd number of $\sigma_i(0)$.
`tally`: multiplicities (`multiplicities`) of rows of $w$ entries, or of single entries if $w = 0$.
`such`: a fixed array with which given equations hold (`Vanishes`) if there is one, and otherwise an unspecified one. `value` and `folded`: decoded oracles (`decodedBinary`, `decodedFolded`). `chart`: an array that solves equations and inequalities (`bestSolvedArray`).
The other kinds are computed arrays (`computedArray`). -/
def determinedOf (σ : Arrays Scalar) : KL.Ghost → List ℕ → Scalar
  | .hot a shape top => within (shape ++ [top]) fun l =>
      if σ a l.dropLast = l.getLastD 0 then 1 else 0
  | .below i a shape => within (125 :: shape) fun l =>
      let n := σ a l.tail
      let n := if n.val < 2 ^ 125 then n else n - σ i [0] + 2 ^ 126
      if n.val.testBit (l.headD 0) then 1 else 0
  | .carries a top => within [top] fun l =>
      ((∑ k ∈ Finset.range (l.headD 0 + 1),
        (σ a [k]).valMinAbs * 256 ^ k) / 256 ^ (l.headD 0 + 1) : ℤ)
  | .quotient i terms count => within [count - 1] fun l =>
      let n := ⌊valueOfTerms (integerView σ (2⁻¹ : ℚ)) 0 terms 0⌋ /
        oddNumber (σ i [0])
      ((n + ∑ k ∈ Finset.range count, 2 ^ 63 * 2 ^ (64 * k)) /
        2 ^ (64 * l.headD 0) % 2 ^ 64 - 2 ^ 63 : ℤ)
  | .tally shape parts j top w => within (shape ++ [top]) fun l =>
      multiplicities (fun i l => if w = 0 then [σ i l]
        else (List.range w).map fun k => σ i (l ++ [k]))
        parts j l.dropLast (l.getLastD 0)
  | .such i shape equations => within shape <|
      Classical.epsilon fun x => ∀ equation ∈ equations,
        Vanishes (Function.update σ i (within shape x)) equation
  | .value oracle => decodedBinary σ oracle
  | .folded oracle => decodedFolded σ oracle
  | .chart T numbers => bestSolvedArray σ T numbers
  | array => computedArray σ array

/-! **The recipes of prover descriptions.** A prover description names the following recipes (`Recipe`). Terms are read over $\mathbb{F}$, over $\mathbb{E}$ or $\mathbb{G}$ (`binaryView`), or modulo the odd number $m_i$ of $\sigma_i(0)$ (`integerView`). Outside $\mathbb{F}$, coins are read off arrays (`definedIn`), and results are stored as 64-bit words (`wordsOf`) or as least non-negative residues.

`witness`: one of the tables. `ghost`: an array that others determine (`determinedOf`).
These read the tape (`RandomTape`). `random` and `words`: the elements or the numbers of one line. The others have an entry for each of consecutive lines. `scalars`: its first element. `elems`, `pairs` and `longs`: the 64-bit words of its $128$-bit, $127$-bit or $b$-bit number. `lateMasks`: its $b$-bit number modulo $m_i$. `fairFlag` is $1$ if $m_i$ is a prime above $2^{125} + 1$ and the $b$-bit numbers of all the lines are at most $2^b - 2^{126}$, and $0$ otherwise.
`body`: terms summed over a cube (`sumOverCube`), at each assignment to parameters. `low`: the low 64-bit words of what terms define over $\mathbb{E}$, here with all coins $0$. The three _stacks_ list the values of several lists of terms.
The round polynomials (`roundPolynomial`) over the four rings, and one in several variables over $\mathbb{E}$. In one variable, coefficients (`coefficients`) in $\mathbb{E}$ are chosen as pairs of 64-bit words, and those in $\mathbb{G}$ as numbers of $127$ bits.
These list values $\mu u + v$, where $\mu$ is entry $j$ of an array of masks and terms give $u$ and $v$. Over $\mathbb{G}$, a factor $u = 0$ is replaced by $1$. Modulo $m_i$, let $N$ be the $b$-bit number of the $j$-th of the lines. If $u$ is no unit or $N \ge m_i \lfloor 2^b / m_i \rfloor$, the value is $N$ instead.
`rows`: blocks of rows, each with its tails (`withTails`), one under another. `join`: arrays one after another along the first index. `eval`: values at points (`valuesAt`). `folded` and `foldAt`: the polynomial over $\mathbb{E}$ whose coefficients are the 64-bit words of an array, at $16$ multiples of each of $n$ points (`binaryPoint`), or, from a given coefficient on, at seven given points.
`binary`: the bits of entries. `count`: multiplicities of entries (`multiplicities`). -/
def recipeOf (recipe : KL.How) : Recipe := fun tables τ (σ, κ) =>
  let m (i : ℕ) : ℕ := oddNumber (σ i [0])
  let E := binaryView σ
  let G := thirdView σ
  let Z (i : ℕ) : Arrays (ZMod (m i)) := integerView σ (m i / 2 + 1 : ℕ)
  let coins {R : Type} (σ : Arrays R) : CoinTable R :=
    fun k i => σ k.2 [i]
  let value {R : Type} [CommRing R] (σ : Arrays R) (terms) : R :=
    valueOfTerms σ (coins σ) terms 0
  let numbers (line top b last : ℕ) := within [top, last] fun l =>
    ((τ.number (line + l.headD 0) b / 2 ^ (64 * l.getD 1 0) %
      2 ^ 64 : ℕ) : Scalar)
  let polynomial (a first length : ℕ) (x : BinaryField) :=
    ∑ k ∈ Finset.Ico first length, E (8 * a + 1) [k / 2, k % 2] * x ^ k
  match recipe with
  | .witness i => tables i
  | .ghost array => determinedOf σ array
  | .random line shape => τ.array line shape
  | .words line shape =>
      within shape fun l => (τ line (flatIndex shape l)).2
  | .scalars line top =>
      within [top] fun l => (τ (line + l.headD 0) 0).1
  | .elems line top => numbers line top 128 1
  | .pairs line top => numbers line top 127 1
  | .longs line top b => numbers line top b (b / 64)
  | .lateMasks i line top b =>
      within [top] fun l => (τ.number (line + l.headD 0) b % m i : ℕ)
  | .fairFlag i line top b => fun _ =>
      if ((m i).Prime ∧ 2 ^ 125 + 2 ≤ m i) ∧
        ∀ j ≤ top, τ.number (line + j) b + 2 ^ 126 ≤ 2 ^ b then 1 else 0
  | .body v cube terms => within (v.map (·.top)) fun l =>
      sumOverCube σ terms (fun x => l.getD (v.idxOf x) 0) cube κ
  | .low v terms => fun l => wordsOf binaryElement v
      (definedArray E 0 v terms) (l ++ [0])
  | .stack sums => within [sums.length - 1] fun l =>
      valueOfTerms σ κ (sums.getD (l.headD 0) []) 0
  | .extStack _ sums => wordsOf binaryElement [⟨sums.length - 1, 0⟩]
      fun l => value E (sums.getD (l.headD 0) [])
  | .lateStack i _ sums => within [sums.length - 1] fun l =>
      (value (Z i) (sums.getD (l.headD 0) [])).val
  | .coefs k cube terms D => roundPolynomial id σ κ k cube terms D
  | .extCoefs _ k cube terms D => wordsOf binaryElement [⟨D, 0⟩]
      (roundPolynomial (fun a : KL.Ef => binaryElement
        (a.c0.v.toNat + 2 ^ 64 * a.c1.v.toNat))
        E (coins E) k cube terms D)
  | .thirdCoefs _ k cube terms D => wordsOf thirdElement [⟨D, 0⟩]
      (roundPolynomial (fun a : KL.Gf => thirdElement a.v.toNat)
        G (coins G) k cube terms D)
  | .lateCoefs i _ k cube terms D => fun l =>
      (roundPolynomial id (Z i) (coins (Z i)) k cube terms D l).val
  | .extCube _ ks cube terms D =>
      wordsOf binaryElement [⟨(D + 1) ^ ks.length - 1, 0⟩] fun l =>
        jointCoefficient D (sumOverCube E terms 0 cube) ks
          (coins E) (l.headD 0)
  | .thirdStack _ masks sums =>
      wordsOf thirdElement [⟨sums.length - 1, 0⟩] fun l =>
        sums[l.headD 0]?.elim 0 fun (j, u, v) => G (8 * masks + 2) [j] *
          (if value G u = 0 then 1 else value G u) + value G v
  | .fairStack i _ masks line b sums =>
    within [sums.length - 1] fun l =>
      let (j, u, v) := sums.getD (l.headD 0) (0, [], [])
      let N := τ.number (line + j) b
      ZMod.val (if N < m i * (2 ^ b / m i) ∧ IsUnit (value (Z i) u)
        then Z i (8 * masks) [j] * value (Z i) u + value (Z i) v else N)
  | .rows columns blocks => blocks.foldr (init := 0) fun B below l =>
      if l.getD 1 0 < B.cnt
      then withTails B.T columns B.cnt (σ B.τ) (σ B.load) l
      else below (l.set 1 (l.getD 1 0 - B.cnt))
  | .join _ parts => parts.foldr (init := 0) fun (a, v) after l =>
      if l.headD 0 ≤ v.top then σ a l
      else after ((l.headD 0 - (v.top + 1)) :: l.tail)
  | .eval x a point row column => valuesAt (point.top + 1)
      (column.top + 1) (row.top + 1) (σ x) (σ a)
  | .folded a length n => fun l =>
      wordsOf binaryElement [⟨n - 1, 0⟩, ⟨15, 1⟩] (fun l =>
        polynomial a 0 length (E 5 [] ^ l.getD 1 0 *
          binaryPoint (2 ^ 31 + l.headD 0 % 2 ^ 31))) (l ++ [0])
  | .foldAt a length x first => wordsOf binaryElement [⟨6, 0⟩] fun l =>
      polynomial a first length (E (8 * x + 2) [l.headD 0])
  | .binary a shape bits => within ((bits - 1) :: shape) fun l =>
      if (σ a l.tail).val.testBit (l.headD 0) then 1 else 0
  | .count shape parts j top => fun l => within [top] (fun v =>
      (multiplicities σ parts j (l.take shape.length)
        (v.headD 0) : Scalar)) (l.drop shape.length)

/-! **Recipes on very long tapes.** Recipes (`recipeOf`) read the tape as it is, with one exception if a line has more than $2^{64}$ cells. Masked values modulo $m_i$ read only $b$-bit numbers. For these, the number in cell $k$ is replaced by the element in cell $2^{64} (\lfloor b/64 \rfloor + 1) + k$, modulo $2^{64}$, if there is such a cell. -/
def recipeFor (cells : ℕ) (recipe : KL.How) : Recipe := fun tables τ =>
  recipeOf recipe tables <| match recipe with
    | .fairStack _ _ _ _ b _ => fun line k =>
        let far := 2 ^ 64 * (b / 64 + 1) + k
        if cells ≤ far then τ line k
        else (0, (τ line far).1.val % 2 ^ 64)
    | _ => τ

/-! **Further conditions.** Arrays $\sigma$ can be subject to conditions of the following further kinds (`KL.Debt`). The kinds `within`, `among`, `ranged` and `format` of `rulesOf` ask nothing here. An index $l$ runs over a listed shape.
Two arrays $x$ and $y$ are _close_ if, at all but $e$ of $n$ places $i$ (`AllBut`), $x(i, l) = y(i, l)$ for all $l$.
Take an oracle $f$, two points $z$ and answers $a$ (`decodedRows`). Finitely many polynomials $w_0, w_1, \dots$ of given length _fit_ the rows from $s$ on if $w_r(z_j) = a(j, s + r)$ for all $r$ and $j$, without the terms of skipped columns, and at all but $e$ of the first $n$ points $x_i$ of the code, $w_r(x_i) = f(i, s + r)$ for all $r$.
A _row_ has $w$ entries, or is a single entry if $w = 0$. Rows of parts (`multiplicities`) are _counted_ by array $c$ if under each $l$ they are, in some order, the rows $v$ of a lookup table, each taken $\sigma_c(l, v)$ times.
An equation over a ring (`Vanishes`) _holds after_ $t$ tosses with coins $\kappa$ if it holds for all coins that agree with $\kappa$ at the vectors $(i, j)$ with $i < t$. An equation _under bounds_ over a view of $\sigma$ lists $t$ and ranges for some arrays. If their entries are integers in these ranges, it has to hold after $t$ tosses, with coins read off the view (`definedIn`).
- `close`: two arrays are close. `near`: an array that has the sums (`nearbyArray`) is close to $r$. `far`: if $\sum_{i < n} z_i K(i, t) = 0$ for all $t < m$, and all but $d$ of the $z_i$ are $0$, then all are.
- `member`: two polynomials fit two rows, and an array has their coefficients outside the skipped columns. `good`: each of some rows is fitted by a polynomial.
- `tally`: the entries of an array are natural numbers with a bounded sum.
- `rowsAmong`: rows occur in a lookup table. `counted` and `countedRows`: entries or rows are counted. `balance`: under each $l$, the entries of two lists of parts have the same product.
- `over`, `third` and `late`: an equation under bounds over $\mathbb{E}$, over $\mathbb{G}$ or the exponents (`exponentView`), and over the rationals or modulo the odd number of $\sigma_i(0)$.
`shaped`: an array is $0$ outside a shape. `follows`: take any arrays that have listed arrays of $\sigma$ under listed numbers, and in which listed arrays are those that the others determine (`determinedOf`). For all coins and all $t$, if some listed equations hold after $t$ tosses, then so do others.
`single`: renumber arrays as in `bestSolvedArray`, and take any place $i$. Two arrays that meet the strict requirements (`MeetsRequirements`) agree within their shape. Two that each meet the strict or the loose ones give listed terms the same value over the rationals, at the assignments of place $i$. Here an array $x$ is read as in the requirements. -/
def FurtherCondition (σ : Arrays Scalar) (condition : KL.Debt) : Prop :=
  let Close (x y : List ℕ → Scalar) n shape e := AllBut e n fun i =>
    ∀ l ∈ indicesWithin shape, x (i :: l) = y (i :: l)
  let Fit (O : KL.Word) (s count : ℕ) (w : ℕ → ℕ → Scalar) :=
    let value first r x :=
      ∑ k ∈ Finset.Ico first O.code.len, w r k * x ^ k
    (∀ r < count, ∀ j < 2,
      σ O.ans [j, s + r] = value O.code.skip r (σ O.z [j])) ∧
    AllBut O.code.e O.code.n fun i =>
      ∀ r < count, σ O.f [i, s + r] = value 0 r (codePoint i)
  let row (w i : ℕ) (l : List ℕ) := if w = 0 then [σ i l]
    else (List.range w).map fun k => σ i (l ++ [k])
  let rows w l (parts : List (ℕ × List ℕ)) := parts.flatMap
    fun (i, shape) => (indicesWithin shape).map (row w i <| l ++ ·)
  let Counted w shape parts j top c := ∀ l ∈ indicesWithin shape,
    (rows w l parts).Perm <| (List.range (top + 1)).flatMap fun v =>
      .replicate (σ c (l ++ [v])).val (row w j [v])
  let Holds {R : Type} [CommRing R] (τ : Arrays R) (κ : CoinTable R)
      (t : ℕ) (equation : KL.Claim) :=
    ∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) →
      ∀ κ', (∀ k, k.1 < t → κ' k = κ k) →
        sumOverCube τ equation.terms e equation.pending κ' = 0
  let Under {R : Type} [CommRing R] (τ : Arrays R) (o : KL.Over) :=
    (∀ i shape low high, (i, shape, low, high) ∈ o.given →
      ∀ l ∈ indicesWithin shape,
        ∃ n : ℤ, low ≤ n ∧ n ≤ high ∧ σ i l = n) →
    Holds τ (fun k i => τ k.2 [i]) o.now o.c
  match condition with
  | .close ⟨x, y, n, shape, e⟩ => Close (σ x) (σ y) n shape e
  | .near ⟨r, y, K, n, m, shape, e⟩ => ∃ x, Close x (σ r) n shape e ∧
      ∀ t < m, ∀ l ∈ indicesWithin shape,
        σ y (t :: l) = ∑ i ∈ Finset.range n, x (i :: l) * σ K [i, t]
  | .shaped i shape => within shape (σ i) = σ i
  | .far K n m d => ∀ z : ℕ → Scalar,
      (∀ t < m, ∑ i ∈ Finset.range n, z i * σ K [i, t] = 0) →
      AllBut d n (z · = 0) → ∀ i < n, z i = 0
  | .member a O s => ∃ w, Fit O s 2 w ∧
      ∀ r < 2, ∀ k ∈ Finset.Ico O.code.skip O.code.len, σ a [k, r] = w r k
  | .good O s count => ∀ r < count, ∃ w, Fit O (s + r) 1 fun _ => w
  | .tally i shape bound => ∃ n : List ℕ → ℕ,
      (∀ l ∈ indicesWithin shape, σ i l = n l) ∧
      ((indicesWithin shape).map n).sum ≤ bound
  | .rowsAmong i shape j top w => ∀ l ∈ indicesWithin shape,
      ∃ v ≤ top, row w i l = row w j [v]
  | .counted shape parts j top c => Counted 0 shape parts j top c
  | .countedRows shape parts j top c w => Counted w shape parts j top c
  | .balance shape parts parts' => ∀ l ∈ indicesWithin shape,
      (rows 0 l parts).flatten.prod = (rows 0 l parts').flatten.prod
  | .over o => Under (binaryView σ) o
  | .third false o => Under (thirdView σ) o
  | .third true o => Under (exponentView σ) o
  | .late none o => Under (integerView σ (2⁻¹ : ℚ)) o
  | .late (some i) o =>
      let m := oddNumber (σ i [0])
      Under (integerView σ ((m / 2 + 1 : ℕ) : ZMod m)) o
  | .follows copied determined premises conclusions => ∀ τ κ t,
      (∀ q ∈ copied, τ q.1 = σ q.2) →
      (∀ q ∈ determined, τ q.1 = determinedOf τ q.2) →
      (∀ c ∈ premises, Holds τ κ t c) → ∀ c ∈ conclusions, Holds τ κ t c
  | .single T numbers =>
      let τ : Arrays Scalar := (numbers[·]?.elim 0 σ)
      let value (x : List ℕ → Scalar) := valueOfTerms
        (integerView (Function.update τ T.T (x ·.tail)) (2⁻¹ : ℚ)) 0
      ∀ i < (T.ps.map (·.top + 1)).prod, ∀ x y,
        let Meets R := MeetsRequirements τ T R i
        (Meets T.more x → Meets T.more y →
          ∀ l ∈ indicesWithin (T.rows.map (·.top)), x l = y l) ∧
        (Meets T.more x ∨ Meets T.loose x →
          Meets T.more y ∨ Meets T.loose y → ∀ terms ∈ T.outs,
          ∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) →
            flatIndex (T.ps.map (·.top)) (T.ps.map e) = i →
            value x terms e = value y terms e)
  | _ => True

/-! **Rules for tables.** Verifier descriptions and prover descriptions list rules for tables $\sigma$. The tables _obey_ them if they agree with the public arrays at the listed numbers, the listed equations hold (`Vanishes`), and so does each listed condition of the following kinds.

- `within`: the entries of an array are integers in a range.
- `among`: its entries occur in a lookup table.
- `ranged`: at every assignment, the value of terms over the rationals (`integerView`) lies in an interval when all coins are $0$.
- `format`: array $5$ satisfies a given condition, if one is given.

The other kinds are further conditions (`FurtherCondition`). -/
def rulesOf (numbers : List ℕ) (rules : List KL.Props)
    (publicArrays σ : Arrays Scalar)
    (IsSecret : (List ℕ → Scalar) → Prop := ⊤) : Prop :=
  (∀ i ∈ numbers, σ i = publicArrays i) ∧
  ∀ R ∈ rules, (∀ equation ∈ R.claims, Vanishes σ equation) ∧
    ∀ condition ∈ R.debts, match condition with
    | .within i shape low high => ∀ l ∈ indicesWithin shape,
        ∃ n : ℤ, low ≤ n ∧ n ≤ high ∧ σ i l = n
    | .among i shape j top => ∀ l ∈ indicesWithin shape,
        ∃ v ≤ top, σ i l = σ j [v]
    | .ranged ⟨terms, low, high, closed⟩ =>
        ∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) →
          let x : ℚ := valueOfTerms (integerView σ 2⁻¹) 0 terms e
          low ≤ x ∧ (x < high ∨ closed ∧ x = high)
    | .format => IsSecret (σ 5)
    | other => FurtherCondition σ other

/-! **The arrays of rules.** The _arrays of_ rules are those of their equations (`Script.arraysIn`) and those that their conditions list. In terms over a view (`binaryView`), $8i + k$ stands for array $i$, unless $k$ is $5$ or $6$. An equation under bounds (`FurtherCondition`) also has the arrays off which it reads coins of the first $t$ tosses. For `follows`, only the arrays of $\sigma$ count. -/
def arraysOfRules (rules : KL.Props) : List ℕ :=
  let viewed (l : List ℕ) := (l.filter (· % 8 ∉ [5, 6])).map (· / 8)
  let under (o : KL.Over) := o.given.map (·.1) ++ viewed
    (Script.arraysIn o.c.terms ++ o.c.terms.flatMap (·.fs.flatMap fun
      | (.vec k, _) | (.pow k _, _) | (.bit k _, _) =>
          if k.1 < o.now then [k.2] else []
      | _ => []))
  rules.claims.flatMap (Script.arraysIn ·.terms) ++
  rules.debts.flatMap fun
    | .within i .. | .tally i .. | .far i .. | .shaped i _ => [i]
    | .among i _ j _ | .rowsAmong i _ j .. | .close ⟨i, j, _, _, _⟩ =>
        [i, j]
    | .near N => [N.r, N.y, N.K]
    | .good O .. => [O.f, O.ans, O.z]
    | .member i O _ => [i, O.f, O.ans, O.z]
    | .counted _ parts i _ j | .countedRows _ parts i _ j _ =>
        i :: j :: parts.map (·.1)
    | .balance _ parts parts' => (parts ++ parts').map (·.1)
    | .ranged I => viewed (Script.arraysIn I.terms)
    | .over o | .third _ o => under o
    | .late i o => i.toList ++ under o
    | .follows copied .. => copied.map (·.2)
    | .single _ numbers => numbers
    | .format => [5]

/-! **Forced arrays.** Let arrays $\sigma$, rules, a list of _inner_ arrays and a condition on secrets be given. Take some arrays that obey the rules with this condition (`rulesOf`) and agree with $\sigma$ at the arrays of the rules that aren't inner, if there are such, and otherwise unspecified arrays. The _forced array_ is array $j$ of these, restricted to a shape. -/
def forcedArray (IsSecret : (List ℕ → Scalar) → Prop)
    (σ : Arrays Scalar) (rules : KL.Props) (inner : List ℕ) (j : ℕ)
    (shape : List ℕ) : List ℕ → Scalar :=
  within shape <| Classical.epsilon (fun τ => rulesOf
    ((arraysOfRules rules).filter (· ∉ inner)) [rules] σ τ IsSecret) j

/-! **The instructions of a prover program.** A prover description (`ParsedProverDescription`) lists _acts_ beside the moves of an IOP's script (`Script.State.after`). These are its steps (`Step`), with further moves that derive its equations or serve the validity checks. They give instructions (`Instruction`) as follows. An act makes an array by a recipe (`recipeFor`), takes the next move, or is there only for the validity check of prover descriptions.

A move that tosses coins or sends something is that instruction. At a query, the prover takes the symbols from its own oracle (`queriedPlaces`). If a move defines an array, the prover computes it, unless the act says that it has been made. It is given by a recipe, or is a decoded matrix (`decodedRows`), a nearby array (`nearbyArray`), a solved array (`solvedArray`) a forced array, for a given condition on secrets (`forcedArray`), or $0$. All other moves give no instruction. -/
def instructionsOf (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar)
    (IsSecret : (List ℕ → Scalar) → Prop) (cells : ℕ) :
    List KL.Act → List KL.Move → List Instruction
  | [], _ => []
  | .own i recipe :: acts, moves =>
      .make i (recipeFor cells recipe) ::
        instructionsOf matrix IsSecret cells acts moves
  | .next made _ :: acts, move :: moves =>
      (match move, made with
      | .draw _ counts arrays _, _ => [.draw counts arrays matrix]
      | .send i shape, _ => [.message i shape]
      | .commit i _ entries, _ => [.oracle i entries]
      | .query i name choice row place entry, _ =>
          [.make i fun _ _ (σ, _) => within [row.top, entry.top]
            fun l => σ name ((queriedPlaces (σ choice) row.top
              place.top).1 (l.headD 0) :: l.tail)]
      | .define i v terms, false =>
          [.make i (recipeOf (.body v [] terms))]
      | .ghost (.is i array), false =>
          [.make i (recipeOf (.ghost array))]
      | .ghost (.isBinary i a shape bits), false =>
          [.make i (recipeOf (.binary a shape bits))]
      | .ghost (.isValue i oracle), false =>
          [.make i fun _ _ (σ, _) => decodedRows σ oracle]
      | .ghost (.isNear i N), false =>
          [.make i fun _ _ (σ, _) => nearbyArray σ N]
      | .ghost (.shaped i _), false => [.make i fun _ _ _ => 0]
      | .ghost (.isRef T), false =>
          [.make T.T fun _ _ (σ, _) => solvedArray σ T]
      | .ghost (.forced i rules inner j shape), false =>
          [.make i fun _ _ (σ, _) =>
            forcedArray IsSecret σ rules inner j shape]
      | _, _ => []) ++ instructionsOf matrix IsSecret cells acts moves
  | _ :: acts, moves => instructionsOf matrix IsSecret cells acts moves

/-! **Listed programs.** A _listed program_ consists of the prover description's data for one IOP and the moves of this IOP in the verifier description. Each is given for the first attempt, and for the second if it differs. The data include acts (`instructionsOf`), terms for a mask, the size of a tape, and rules. Where the prover description or the verifier description lists several versions of these, only the first is read. -/
structure ListedProgram where
  data : KL.Klv.Scroll × Option KL.Klv.Scroll
  moves : List KL.Move × Option (List KL.Move)

/-! **An attempt of a listed program.** The second attempt has the data or the moves of the first where it has none of its own. -/
def ListedProgram.attempt (P : ListedProgram) :
    (second : Bool) → KL.Klv.Scroll × List KL.Move
  | false => (P.data.1, P.moves.1)
  | true => (P.data.2.getD P.data.1, P.moves.2.getD P.moves.1)

/-! **The listed program of a batch.** A length variant of a verifier description and its prover description (`ParsedProverDescription`) contain a listed program for the online IOP. -/
def listedBatchProgram (T : KL.Klv.Papers)
    (proverDescription : KL.Klv.Scrolls) :
    ListedProgram := ⟨proverDescription.batch, T.moves⟩

/-! **The listed programs of the one-time proofs.** They also contain one for the commit and for the link IOP of each secret. The moves are those of the commitment format's scripts (`formatOf`). -/
def listedOneTimeProgram (T : KL.Klv.Papers)
    (proverDescription : KL.Klv.Scrolls)
    (ofSafeguard linking : Bool) : ListedProgram :=
  let S := halfOf T ofSafeguard
  let proofs := if linking then S.links.getD S.ties else S.ties
  { data := match ofSafeguard, linking with
      | false, false => proverDescription.model
      | false, true => proverDescription.link
      | true, false => proverDescription.guard
      | true, true => proverDescription.guardLink
    moves := (proofs.1.moves, proofs.2.map (·.moves)) }

/-! **Listed acts.** A listed act is written out, or it names a branch $d$, a number $i$ and a degree. Then take claim $i$ of branch $d$ after the moves taken so far (`Script.State.after`), and let $k$ be its first pending vector of coins. The act makes the round polynomial (`roundPolynomial`) of the claim's terms, apart from those in which $k$ occurs only once, as $\kappa_k$ (`Script.coin`). If there is no such claim or vector, it makes an empty `stack` (`recipeOf`). -/
def actsOf : List KL.Cue → List KL.Move → Script.State → List KL.Act
  | [], _, _ => []
  | .act (.next made n) :: listed, move :: moves, z =>
      .next made n :: actsOf listed moves (z.after move)
  | .act act :: listed, moves, z => act :: actsOf listed moves z
  | .coefs a d i D :: listed, moves, z =>
      let Once (k : ℕ × ℕ) (t : KL.Term) := Script.coin k ∈ t.fs ∧
        ∀ f ∈ t.fs.erase (Script.coin k), ∀ n,
          f.1 ∉ [KL.Head.vec k, .pow k n, .bit k n]
      .own a (match z.branches[d]?.bind (·[i]?) with
        | some ⟨k :: rest, terms⟩ =>
            .coefs k rest (terms.filter (¬Once k ·)) D
        | _ => .stack []) :: actsOf listed moves z

/-! **Reading a prover program.** A listed program (`ListedProgram`), the first state of its script, a condition on secrets for each random string, and rules give a prover program (`ProverProgram`).

- Its instructions are those of each attempt's acts and moves (`actsOf`, `instructionsOf`).
- Its numbers of lines and cells are the largest that any attempt of some given listed programs states.
- Its mask is defined by the first attempt's terms (`definedArray`), which also read the random arrays that this attempt makes. -/
def proverProgramOf (matrix : ℕ → (ℕ → ℕ) → List ℕ → Scalar)
    (P : ListedProgram) (start : Script.State)
    (IsSecret : List Bytes → (List ℕ → Scalar) → Prop)
    (sameTapes : List ListedProgram)
    (Rules : Arrays Scalar → Arrays Scalar → Prop) : ProverProgram :=
  let draft second := (P.attempt second).1.drafts.getD 0 {}
  let acts second :=
    actsOf (draft second).cues (P.attempt second).2 start
  let largest (f : KL.Klv.Scroll → ℕ) : ℕ := (sameTapes.flatMap fun Q =>
    [f (Q.attempt false).1, f (Q.attempt true).1]).foldr max 0
  let random := (acts false).filterMap fun
    | .own i (.random line shape) => some (i, line, shape)
    | _ => none
  { instructions second string := instructionsOf matrix
      (IsSecret string) (largest (·.size)) (acts second)
      (P.attempt second).2
    lines := largest (·.slots), cells := largest (·.size), Rules
    mask τ σ := definedArray
      (fun i => (random.lookup i).elim (σ i) fun a => τ.array a.1 a.2) 0
      (draft false).maskParams (draft false).maskBody }

/-! **Prover programs with tapes of one size.** The safeguard's two listed programs share one size of tape. So do the weights' two and that of the online IOP. -/
def sameTapes (T : KL.Klv.Papers) (proverDescription : KL.Klv.Scrolls)
    (ofSafeguard : Bool) : List ListedProgram :=
  let P := listedOneTimeProgram T proverDescription ofSafeguard
  if ofSafeguard then [P false, P true]
  else [P false, listedBatchProgram T proverDescription, P true]

/-! **The equations on the spare rows.** A length variant lists equations on the spare rows under the safeguard. A matrix _solves_ them beside arrays $\sigma$ if they hold (`Vanishes`) for $\sigma$ with the matrix as array $5$. -/
abbrev SolvesSpareRows (T : KL.Klv.Papers) (σ : Arrays Scalar)
    (matrix : List ℕ → Scalar) : Prop :=
  ∀ equation ∈ T.index.carried,
    Vanishes (Function.update σ 5 matrix) equation

/-! **The prover programs of the one-time proofs.** The listed programs of a secret's commit and link IOP are read with the verifier description's matrices (`matricesOf`), the first state of their scripts (`Script.start`), with an index exactly if the secret's commitment format has one (`formatOf`), and the same rules (`rulesOf`). These are the verifier description's rules for the secret, those of the first commit attempt's data, and for the safeguard the verifier description's equations on its spare rows. Conditions on weights and safeguards may be given, which only the instructions read. The safeguard's also asks that the matrix solve these equations (`SolvesSpareRows`) beside the public arrays (`publicArraysOf`). -/
def oneTimeProgramOf (F : KL.Final.PublicFiles)
    (proverDescription : KL.Klv.Scrolls)
    (ofSafeguard linking : Bool)
    (conditions : ((List ℕ → Scalar) → Prop) ×
      ((List ℕ → Scalar) → Prop) := (⊤, ⊤)) :
    ProverProgram :=
  let T := F.schedules
  let H := halfOf T ofSafeguard
  let P := listedOneTimeProgram T proverDescription ofSafeguard
  let IsSecret string M := if ofSafeguard then conditions.2 M ∧
      SolvesSpareRows T
        (publicArraysOf T true H.part.data H.data string) M
    else conditions.1 M
  proverProgramOf (matricesOf T.kinds) (P linking)
    (Script.start H H.part (H.part.near.filter (·.2.exact)).isSome)
    IsSecret
    (sameTapes T proverDescription ofSafeguard)
    (rulesOf (H.part.data.map (·.1))
      [H.part.rules.getD 0 {}, (P false).data.1.promised.getD 0 {},
        ⟨if ofSafeguard then T.index.carried else [], []⟩] · ·)

/-! **The prover program of a batch.** The prover program of the online IOP has the verifier description's rules for a batch, those of its first attempt's data, and further equations that the prover description lists. It also asks that array $12$ solve the equations on the spare rows (`SolvesSpareRows`) beside the tables. A condition on weights may be given, which only the instructions read. -/
def batchProgramOf (F : KL.Final.PublicFiles)
    (proverDescription : KL.Klv.Scrolls)
    (IsWeights : (List ℕ → Scalar) → Prop := ⊤) : ProverProgram :=
  let T := F.schedules
  proverProgramOf (matricesOf T.kinds)
    (listedBatchProgram T proverDescription)
    (Script.batchStart T) (fun _ => IsWeights)
    (sameTapes T proverDescription false) fun publicArrays σ =>
      rulesOf (T.part.data.map (·.1))
        [T.part.rules.getD 0 {},
          proverDescription.batch.1.promised.getD 0 {},
          ⟨(proverDescription.fills.getD 0 {}).knows, []⟩]
        publicArrays σ ∧
      SolvesSpareRows T σ (σ 12)

/-! **The symbols opened by moves.** The number of symbols of an oracle that moves _open_ is the total number of rows of their queries to it (`queriedPlaces`), so repeated places count again. -/
def symbolsOpened (moves : List KL.Move) (oracle : ℕ) : ℕ :=
  (moves.map fun
    | .query _ name _ row _ _ => if name = oracle then row.top + 1 else 0
    | _ => 0).sum

/-! **The symbols opened by a batch.** A batch _opens_ the larger of the numbers of symbols that its first attempt opens (`symbolsOpened`) of the two copies, which are oracles $1$ and $8$. -/
def batchOpens (T : KL.Klv.Papers) : ℕ :=
  max (symbolsOpened T.moves.1 1) (symbolsOpened T.moves.1 8)

/-! **The tails left by a one-time proof.** In a one-time proof, the word is oracle $1$ and the copy is oracle $6$. Its first attempt uses one tail of an oracle for each symbol that it opens, and $2 + m$ for each answer that the prover description's data list for the oracle. The data also give $m$, or else it is $0$. The proof _leaves_ the other tails, if any. If answers skip $s > 0$ columns, only $s + 2$ tails count. -/
def tailsLeft (T : KL.Klv.Papers) (proverDescription : KL.Klv.Scrolls)
    (ofSafeguard linking : Bool) (oracle : ℕ) : ℕ :=
  let P := listedOneTimeProgram T proverDescription ofSafeguard linking
  let view := P.data.1.view
  let H := halfOf T ofSafeguard
  (if H.code.skip = 0 then H.tail else H.code.skip + 2) -
    (symbolsOpened P.moves.1 oracle +
      (2 + (view.more.lookup oracle).getD 0) *
        view.answers.countP (·.2.1 = oracle))

/-! **The number of batches for a copy.** Informally, each opened symbol of a copy uses up one of its random tails (`withTails`). A copy _suffices_ for $\lfloor t / s \rfloor$ batches, and for none if $s = 0$. Here $s$ is the number of symbols that a batch opens, and $t$ is the least number of the copy's tails that any of the four one-time proofs leaves. -/
def batchesPerCopy (T : KL.Klv.Papers)
    (proverDescription : KL.Klv.Scrolls) :
    ℕ :=
  let left ofSafeguard linking :=
    tailsLeft T proverDescription ofSafeguard linking 6
  min (min (left false false) (left true false))
    (min (left false true) (left true true)) / batchOpens T

end Statements
