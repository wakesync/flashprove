-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover runs most of the verifier's sums as a circuit, and proves the run (spec/PROTOCOL.md, section 12). -/
import Protocol.Index
import Protocol.Hiding.Rerun
namespace Readable
open KL List

/-- An address (card, wire) has eight digits. -/
def addressesOf (file cards unit n16 n2 n1 nx : ℕ) : Indexed := .addresses file (2 ^ unit * (16 * n16 + 2 * n2 + n1))
  (digitBits (log2 (2 ^ unit * (n16 + n2 + n1 + nx)) + log2 cards) 8)
/-- **The index** has the planes of all matrices that the stages will pick, and the digits of the circuit's addresses. -/
def indexStack (file : ℕ) (points : Leaf) : P (Stack × IndexState) := do
  let c ← cards; let used := bySize ((← choicesAhead "matrix").filterMap (matrices[·]?))
  let [unit, n16, n2, n1, nx] ← choicesAhead "circuit" | throw "circuit"
  let all := (if used.isEmpty then [] else [Indexed.planes used]) ++ [addressesOf file c unit n16 n2 n1 nx]
  let kept := (starts (all.map fun x => c * (x.layout 0 c (2 ^ 27) 512).rows)).zip all
  let (word, answers) ← defineIndex (2 ^ 31) (2 ^ 27) 512 kept
  pure (← newStack word answers points 0 (2 ^ 27) 512, { kept })
def startIndex (file : ℕ) (points : Leaf := ⟨indexZ, [2]⟩) : P (Stack × IndexState) := do
  let x ← indexStack file points; hint "index" x.1.oracle; pure x

/-- **The delegation point.** The claim starts anew. Returns the inputs (Protocol/CircuitInputs), to which more may be added. -/
def handOver (x : Circuit) (outputs : Leaf) (more : List Leaf) : P Leaf := do
  require (!(← get).handed ∧ (← get).answered) "no delegation point"
  let inputs ← newLeaf "inputs" [x.cards * x.fed]
  let words := if (← get).share != 0 then some wordsNumber else none
  let x := { x with inputs := (inputs :: more).map (·.id), outputs := outputs.id, words }
  modifyGet fun s =>
    (inputs, { s with handed := true, known := #[], delegated := some (s.steps.size, x), record.ahead := s.record.said })

/-- **Step 2.** Adds phi as wire last, and batches in under gamma eq(tau) that each wire is its input or the sum of its gates.
Returns the weights on cards and gates that the gates are owed. -/
def batchInWires (unit n16 n2 n1 nx last : ℕ) (W : Secret) (x outputs : Leaf) (tau : List Coin) (gamma : Coin) :
    O (Arr × Leaf) := do
  let c ← cards; let U := 2 ^ unit; let units := n16 + n2 + n1 + nx; let wires := U * units; let g := log2 wires
  let onCard ← eqFrom tau g c; let onUnit ← eqFrom tau unit units; let onLow ← eqFrom tau 0 U
  let onWire (f : Ix → Ex) := sum u < units, l < U; gamma * onUnit [u] * onLow [l] * f (U * u + l)
  claim W fun w => -w [0, last] - sum card < c; onCard [card] * onWire (w [card, ·])
  addKnown (sum card < c, r < U * nx; onCard [card] * onWire (same · (↑(wires - U * nx) + r)) * x [c * r + card])
  let direct := (← parameters).direct
  addKnown (if direct then sum card < c, i < last + 1; onCard [card] * onWire (same · i) * outputs [card, i] else 0)
  let kinds := if direct then [] else [(16, n16, 0, 0), (2, n2, n16, 16 * n16), (1, n1, n16 + n2, 16 * n16 + 2 * n2)]
  return (onCard, ← define "on gates" <| arr i < U * (16 * n16 + 2 * n2 + n1);
    total (kinds.map fun ((fan : ℕ), n, wire, gate) =>
      sum r < U * n, f < fan; same i (↑(U * gate) + fan * r + f) * onWire (same · (↑(U * wire) + r))))
/-- The same for the words, which are the last inputs. -/
def batchInWords (unit units nx : ℕ) (w : Leaf) (kept : Kept) (tau : List Coin) (gamma : Coin) : O Unit := do
  let c ← cards; let U := 2 ^ unit; let n := w.shape[0]! / U
  require (w.shape = [U * n, c] ∧ n ≤ nx) "words"
  let onCard ← eqFrom tau (log2 (U * units)) c; let onUnit ← eqFrom tau unit units
  claimWords kept (arr card < c, u < n; onCard [card] * gamma * onUnit [↑(units - n) + u]) (← eqFrom tau 0 U)
def asInputs (c fed : ℕ) (w : Leaf) : Arr := arr i < c * fed;
  sum j < w.shape[0]!, card < c; same i (↑(c * fed - w.shape.prod) + c * j + card) * w [j, card]
/-- A bare sum-check over (card, side, high, low) parts each product in two. -/
def partFactors (shape : List ℕ) (coefs on : List Arr) (source : ℕ → Source) : O (List Arr × List Arr) := do
  let left := (← moveOpenly (sources := pure ((range coefs.length).map source)) (coefs.map fun coef =>
    unknowns 2 shape [([1], coef), ([0], on[0]!), ([2], on[1]!), ([3], on[2]!)])).left
  pure (left.flatMap fun r => r.coefs.map fun coef => arr s < 2; coef * r.eq 1 s, left[0]!.weights.eraseIdx 1)
/-- **Step 4.** A sum over (card, side, gate) of eight factors eq(sigma_d, digit d of the address), which are parted by halves. -/
def openAddresses (file : ℕ) (addresses : Kept) (high U : ℕ) (bits : List ℕ) (sigma : List Coin) (onSide : Arr) (on : List Arr) :
    O Unit := do
  let c ← cards
  let part (x : List Arr × List Arr) := do
    hint "factors" (file, high, U, bits, sigma, x.1.length)
    partFactors [c, 2, high, U] x.1 x.2 ([0, ·, file, high, U, x.1.length] ++ bits, [coinVector sigma])
  let (coefs, on) ← part ([onSide], on) >>= part >>= part
  let tables ← (bits.zip (starts bits)).mapM fun (n, low) => eqFrom sigma low (2 ^ n)
  let rows := (bits.map (2 ^ ·)).sum
  let onRow ← define "on digits" (arr row < rows, s < 2; onPlanes 0 tables (coefs.map (· [s])) row)
  addresses.claim 0 (arr card < c, line < rows * 2 * high; sum row < rows, s < 2, h < high;
    same line (high * (2 * row + s) + h) * on[0]! [card] * onRow [row, s] * on[1]! [h]) on[2]!
  addresses.close
/-- **Step 3.** Over the gates A_0 x A_1, with A_s[i] the wire at address s of gate i, beside (output wires) x (sheet).
Then over the wires P' x W, where P'[j] adds the weights of all (s, i) with the address j. -/
def overGates (x : Circuit) (unit high wires : ℕ) (W : Secret) (onCard onGate : Arr) (sheets : List Secret) (sizes : List ℕ)
    (addresses : Kept) : O Unit := do
  let c ← cards; let U := 2 ^ unit; let gates := U * high; let g := log2 wires
  hint "gates" (x, sizes, W, sheets)
  let ⟨_, atGate :: products, _, _⟩ ← move (unknowns 2 [c, gates] [([0], onCard), ([1], onGate)] :: sizes.map (unknowns 2 [c, ·]))
    | throw "gates"
  for (r, s, n, (first : ℕ)) in products.zip (sheets.zip (sizes.zip (starts sizes))) do
    claim W fun w => sum card < c, i < n; r.coef 0 * r.eq 0 card * r.eq 1 i * w [card, first + i]
    claim s fun v => sum card < c, i < n; r.coef 1 * r.eq 0 card * r.eq 1 i * v [card, i]
  let onSide ← define "on sides" (arr s < 2; same s 0 * atGate.coef 0 + same s 1 * atGate.coef 1)
  hint "scattered" (x, onSide, atGate, W)
  let ⟨sigma, [atWire], _, _⟩ ← move [unknowns 2 [c, 2 ^ g]] | throw "wires"
  claim W fun w => sum card < c, j < wires; atWire.coef 1 * atWire.eq 0 card * atWire.eq 1 j * w [card, j]
  openAddresses x.file addresses high U (digitBits (g + log2 c) 8) sigma (arr s < 2; atWire.coef 0 * onSide [s])
    [atGate.weights[0]!, ← eqFrom atGate.points[1]! unit high, ← eqFrom atGate.points[1]! 0 U]

/-- The claim comes to read <c, V> + <c', P> = phi. Returns the outputs (these weights and phi), V, P and their sizes. -/
def toOutputs : O (Leaf × List Secret × List ℕ) := do
  let c ← cards
  let some pool := (← getThe Oracles).pool | throw "no masks"
  let values ← newSheet "values"
  reducePlain values
  shareFolds values
  let sheets := [values, pool.sheet]; let weights ← sheets.mapM (·.weights); let known ← absorb
  noTermsLeft
  let sizes := weights.map (·.shape[1]!); let last := sizes.sum
  let wholes ← (sheets.zip sizes).mapM fun (s, n) => return { (← s.state).all with shape := [c, n] }
  let outputs ← define "outputs" <| arr card < c, i < last + 1; total (weights.zipWith (fun w (first : ℕ) =>
    sum j < w.shape[1]!; same i (first + j) * w [card, j]) (starts sizes)) - same card 0 * same i last * known []
  pure (outputs, wholes, sizes)
/-- **Step 1.** The wires. -/
def commitWires (x : Circuit) (wires : ℕ) (inputs : List Leaf) (outputs : Leaf) (masks := 1024) : O Secret := do
  let sheet ← newSheet "cells"; let W ← sheet.add [wires]
  hint "wires" (x, inputs, outputs, W)
  addFolds sheet; sheet.addPool masks; sheet.commit; openFolded; resumeFolds; pure W
/-- **The delegation.** All terms are on the sheet of the pool and on oracles that can be opened. Each card has wires in units
of U: sums of 16, 2 and 1 gates, the outputs first, and then inputs. file is the number of the circuit in the key.
A class's last inputs are the model's words on (number, card), which a kept oracle holds. -/
def delegate (file : ℕ) (words : Option (Leaf × Kept) := none) : I Unit := do
  let [unit, n16, n2, n1, nx] ← choice "circuit" | throw "circuit"
  require (9 ≤ unit ∧ unit ≤ 20 ∧ ∀ n ∈ [n16, n2, n1, nx], 0 < n ∧ n ≤ 1024) "circuit"
  require ((← get).deferred.isEmpty ∧ (← get).signs.isNone) "terms are left"
  let c ← cards; let U := 2 ^ unit; let wires := U * (n16 + n2 + n1 + nx); let g := log2 wires
  let (outputs, sheets, sizes) ← toOutputs; let last := sizes.sum
  require (last < U * n16) "the circuit has no room for its outputs"
  let y ← words.toList.mapM fun (w, _) => define "words" (asInputs c (U * nx) w)
  let circuit : Circuit := ⟨[], 0, file, c, 2 ^ g, U * n16, U * n2, U * n1, U * nx, last + 1, none⟩
  let x ← handOver circuit outputs y
  let direct := (← parameters).direct
  let line ← (words.filter fun _ => direct).mapM fun (w, kept) => return (← polynomialIn w outputs 64, w, kept)
  -- From here on the verifier computes all definitions itself.
  let spare := if line.isSome then wires - U else 0
  let W ← commitWires circuit (wires - spare) (x :: y) outputs (1024 + c * spare)
  let addresses ← keepInIndex (addressesOf file c unit n16 n2 n1 nx)
  if let some (y, w, kept) := line then alongLine unit y w kept sheets sizes; addresses.close; return
  let tau ← point (g + log2 c); let gamma ← coins
  (for (w, kept) in words do batchInWords unit (n16 + n2 + n1 + nx) nx w kept tau gamma : O Unit)
  (batchInWires unit n16 n2 n1 nx last W x outputs tau gamma >>= fun (onCard, onGate) =>
    overGates circuit unit (16 * n16 + 2 * n2 + n1) wires W onCard onGate sheets sizes addresses : O Unit)
end Readable
