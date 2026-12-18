-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Prime.lean: the prime, the late coins and the positions in distinct cells that a label's strings make. -/
import KL.PrimePow
namespace KL
open scoped NNRat

/-- How often 2 divides n. -/
def twos (n : ℕ) : ℕ := if n % 2 = 0 ∧ n ≠ 0 then twos (n / 2) + 1 else 0
decreasing_by omega
/-- One of x, x ^ 2, x ^ 4, ... (so many) is c - 1. -/
def climbs (c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | s + 1, x => x == c - 1 || climbs c s (x * x % c)
/-- The test of Miller and Rabin on c at the base b. -/
def strong (c b : ℕ) : Bool :=
  let s := twos (c - 1)
  let x := powMod c b ((c - 1) / 2 ^ s)
  x == 1 || climbs c s x
def candidate (a : ℕ) : ℕ := 2 ^ 125 + 1 + 2 * (a % (7 * 2 ^ 121))
/-- The candidate of string i passes at the bases of the next 208 strings. -/
def passesAt (x : ℕ → ℕ) (i : ℕ) : Bool :=
  let c := candidate (x i)
  c != 2 ^ 125 + 1 && (List.range 208).all fun k => strong c (1 + x (i + (k + 1)) % (c - 1))
def primeFrom (x : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 2 ^ 125 + 27
  | left + 1, i => if passesAt x i then candidate (x i) else primeFrom x left (i + 209)
/-- The drawn prime; the label has 209 * 16384 strings, of which few are read. -/
def primeOf (x : ℕ → ℕ) : ℕ := primeFrom x 16384 0
def lateCoin (a : ℕ) : ℕ := 2 + a % 2 ^ 125
/-- 2 ^ (i - 2048) modulo an odd q. -/
def twoPower (q i : ℕ) : ℕ := if i < 2048 then powMod q ((q + 1) / 2) (2048 - i) else powMod q 2 (i - 2048)
/-- 7 * 2 ^ 115 is over 2 ^ 117.8. -/
def errPrime (L : ℕ) : ℚ≥0 := (L / 125 : ℕ) / (7 * 2 ^ 115) + 1 / 2 ^ 193

/-- Positions q, q + 1, ... (so many); entry lists the cells, of which those from q on are left. -/
def cellsFrom (n cell : ℕ) (x : ℕ → ℕ) : ℕ → ℕ → (ℕ → ℕ) → List ℕ
  | 0, _, _ => []
  | left + 1, q, entry =>
    let v := x q % (n - q * cell)
    let j := q + v / cell
    let moved := entry q
    (cell * entry j + v % cell) :: cellsFrom n cell x left (q + 1) fun i => if i = j then moved else entry i
/-- t positions under n, in distinct cells. -/
def cellPlaces (n cell t : ℕ) (x : ℕ → ℕ) : List ℕ := cellsFrom n cell x t 0 id

end KL
