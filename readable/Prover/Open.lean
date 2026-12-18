-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The messages of a bare move, from what the move notes. -/
import Prover.Index
noncomputable section
namespace Readable.Direct
open KL Finset Function Sumcheck IndexEnd
variable [Setting]
local notation "c" => Setting.parameters.cards
/-- Entry i of message a, for products of the arrays Y. Behind the rounds come the factors at the point. -/
def bareEntry (g : Degrees) (ss : List Summand.V) (Y : ℕ → ℕ → Values) (ρ : ℕ → F) (a i : ℕ) : F := if a < g.rounds then
    coefsOf (g.at' a) (fun x => part g.rounds (fun ρ => ∑ n ∈ range ss.length, ss[n]!.product ρ g.rounds (ss[n]!.operand ρ (Y n)))
      (a + 1) (update (upToRound a ρ) a x)) (exponent i)
  else ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!), ∑ j ∈ range ss[n]!.unknown.length,
    if i = padsOf.V (ss.take n) + j then ss[n]!.operand ρ (Y n) j else 0
/-- eq at the digits of the addresses, on (card, side, high, low). -/
def digitFactors (file high U : ℕ) (bits : List ℕ) (sigma : List CoinV) : List Values := (bits.zip (starts bits)).map fun q is =>
  eqAtV ((sigma.drop q.2).take q.1)
    (Word.digitOf (Setting.files file) q.2 q.1 (2 * (U * high) * is[0]! + (U * (high * is[1]! + is[2]!) + is[3]!)))
def inHalves (f : List Values) : ℕ → List (Values × Values)
  | 1 => [(f[0]! * f[1]! * (f[2]! * f[3]!), f[4]! * f[5]! * (f[6]! * f[7]!))]
  | 2 => [(f[0]! * f[1]!, f[2]! * f[3]!), (f[4]! * f[5]!, f[6]! * f[7]!)]
  | _ => [(f[0]!, f[1]!), (f[2]!, f[3]!), (f[4]!, f[5]!), (f[6]!, f[7]!)]
def coinsIn (y : ArrV) : List CoinV := (List.range y.shape[0]!).map fun j => ⟨1, 0, fun _ => y [j]⟩
def openOperands : List ℕ → List ArrV → List Values
  | 0 :: i :: file :: high :: U :: n :: bits, [sigma] =>
    let p := (inHalves (digitFactors file high U bits (coinsIn sigma)) n)[i]!; [p.1, p.2]
  | [kind, j, s, places, range, g, committed, a, a', b, b', d, d'], x :: y :: ws =>
    let A : Matrix := ⟨places, [(a, a'), (b, b'), (d, d')], range, g, committed⟩; let P card i := x [card] * y [i]
    let T : ℕ → Values := Classical.epsilon (A.PlanesOf Setting.string c s)
    if kind = 1 then (fun is => firstSums A c Setting.string s j P is[0]! is[1]! is[2]!) ::
      IndexEnd.runs (fun is row =>
        if is[1]! < (A.gathers c)[j]!.1.cells then T (1 + j) [is[0]!, row, 16 * is[1]! + is[2]!] else 0) 0 ws
    else if kind = 2 then [along (fine A) P, along (fine A) (T 0 [·, 1, ·])]
    else along [c, places / c] P :: IndexEnd.runs (fun is row => T 0 [is[0]!, row, is[1]!]) (A.rows c)[j]! ws
  | _, _ => []
def openSummand (l : List (List ℕ)) (ys : List ArrV) : Summand.V × List Values :=
  let ops := openOperands l[0]! (ys.drop (l.length - 2)); (unknowns.V ops.length l[1]! ((l.drop 2).zip (ys.map (·.entry))), ops)
/-- **The messages follow** from the numbers and arrays. -/
def VouchedV.entry (x : VouchedV) : ℕ → ℕ → F :=
  let all := x.numbers.zipWith openSummand x.read.tail; let rounds := (all.map (Summand.rounds.V ·.1)).foldl max 1
  let ss := all.map (Summand.placed.V ·.1 rounds)
  bareEntry (degrees.V rounds ss true) ss (fun n i => (all[n]!.2)[i]!) (pointOf (coinsIn (x.read[0]!)[0]!))
def VouchedV.Right (x : VouchedV) : Prop := ∀ a < x.said.length, ∀ i < x.said[a]!.shape[0]!, x.said[a]! [i] = x.entry a i
end Readable.Direct
