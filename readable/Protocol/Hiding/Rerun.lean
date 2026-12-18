-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a class does if its circuit fails the check (Text.expandChecked). Definitions that read a model's words are polynomials
in these, and can run again at another point. -/
import Protocol.Stack
import Protocol.Matrix
namespace Readable
open KL

abbrev Definition := ℕ × List Var × List KL.Term
/-- Arrays that depend on the words, each with a bound on its degree. -/
abbrev DegreeOf := Std.HashMap ℕ ℕ
def DegreeOf.factor (d : DegreeOf) : Factor → ℕ
  | (.leaf id, _) => d.getD id 0 | (.power id, e :: _) => d.getD id 0 * e.most | _ => 0
def DegreeOf.body (d : DegreeOf) (body : List KL.Term) : ℕ := (body.map fun t => (t.fs.map d.factor).sum).foldr max 0
/-- The definitions that depend on these arrays. -/
def dependent : List Step → DegreeOf → List Definition × DegreeOf
  | [], d => ([], d)
  | .define id vs body :: steps, d => if ∀ i ∈ ids body, i ∉ d then dependent steps d else
    let rest := dependent steps (d.insert id (d.body body)); ((id, vs, body) :: rest.1, rest.2)
  | _ :: steps, d => dependent steps d
/-- Defines them once more, with copies in place of arrays. -/
def defineAgain : List Definition → Std.HashMap ℕ ℕ → P (Std.HashMap ℕ ℕ)
  | [], copy => pure copy
  | (id, vs, body) :: rest, copy => do
    let x ← computed "again" []; emit (.define x.id vs (body.map (.reid fun i => copy.getD i i)))
    defineAgain rest (copy.insert id x.id)
/-- y as a polynomial of at most this degree in the words. -/
def polynomialIn (words y : Leaf) (degree : ℕ) : P (Arr → P Leaf) := do
  require (words.id = wordsNumber) "words"; require (!(← get).advice) "advice"
  let (definitions, d) := dependent (← get).steps.toList {(words.id, 1)}
  require (d.getD y.id 0 ≤ degree) "the degree in the words"
  pure fun x => do
    let point ← define "point" { x with shape := words.shape }
    define "at the point" (Leaf.mk ((← defineAgain definitions {(words.id, point.id)}).getD y.id y.id) y.shape)

/-- Masked coefficients g, a coin s, the masked words u, t = 1 / s, the outputs y at t u, and weights on the words. -/
structure Line where
  (s : Coin) (g u t y : Leaf) (onLow onRun : Arr)
def drawLine (unit n : ℕ) (outputs : Arr → P Leaf) (m : Secret) (w : Leaf) : P Line := do
  let c ← cards; let U := 2 ^ unit
  let g ← send "masked coefficients" [64]
  newWork (← parameters).bitsWork
  let s ← strings 1 (risk := degreeRisk 65)
  hint "masked words" (s, m, w); let u ← send "masked words" [U * n, c]
  let t ← define "inverse" (arr ; s.pow (prime - 2))
  let y ← outputs (arr j < U * n, card < c; t [] * u [j, card])
  pure ⟨s, g, u, t, y, ← eqArray (← point unit) U, ← coinsByCard [n]⟩
def Line.claim (x : Line) (U n : ℕ) (m : Secret) (wholes : List Secret) (sizes : List ℕ) : P Unit := do
  let c ← cards
  for (whole, size, (first : ℕ)) in wholes.zip (sizes.zip (starts sizes)) do
    Readable.claim whole fun v => sum card < c, i < size; x.y [card, first + i] * v [card, i]
  let each (f : Ix → Ix → Ex) := sum card < c, h < n, l < U; x.onRun [card, h] * x.onLow [l] * f card (U * h + l)
  let powers (f : Ix → Ex) := sum k < 64; x.t.power (k + 1) [] * f k
  Readable.claim m fun m => each (fun card j => m [card, 64 + j]) + powers (m [0, ·])
  addKnown (-x.y [0, sizes.sum] - each (fun card j => x.u [j, card]) - powers (x.g [·]))
/-- The claim on the oracle that holds the words. -/
def claimWords (kept : Kept) (a b : Arr) : O Unit := do
  require (!(← get).stack[kept.stack]!.tested) "the words are opened"; kept.claim 0 a b; kept.close
/-- **A class without a circuit.** The outputs are polynomials in the words w. The prover sends the coefficients g_1 to g_64 of
the old claim along the line w + t m, under masks, and then u = m + s w, so that t u is on the line. The verifier adds the
old claim there less the sum of g_k t^k, and batches in that u is right. -/
def alongLine (unit : ℕ) (outputs : Arr → P Leaf) (w : Leaf) (kept : Kept) (wholes : List Secret) (sizes : List ℕ) : O Unit := do
  let c ← cards; let U := 2 ^ unit; let n := w.shape[0]! / U
  require (w.shape = [U * n, c]) "words"
  let m ← masks [c, 64 + U * n]
  hint "line" (outputs, m, w, wholes, sizes)
  let x ← drawLine unit n outputs m w; x.claim U n m wholes sizes
  claimWords kept (arr card < c, h < n; x.s * x.onRun [card, h]) x.onLow
end Readable
