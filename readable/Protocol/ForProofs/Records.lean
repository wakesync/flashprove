-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What hides each message, and counts of a run. -/
import Protocol.Steps
namespace Readable
open KL List

/-- What hides an oracle. A row has length coefficients, of which the first tails are random; answers at so many points leave out
the first skip. The rows in the range uniform are random throughout, and what is shown of them follows from the last checks. -/
structure Veil where
  (length tails skip points : ℕ) (uniform : ℕ × ℕ := (0, 0))
/-- What hides a message: committed masks; nothing, as public values decide it, at once or by a check; or the random coefficients
of the oracle, or of the copy, whose values at these points it has; or long masks modulo the drawn prime q. -/
inductive Cover | masked | bare | solved | answers (oracle : Codeword) (points : Leaf) | copy (points : Leaf) | late (q : Leaf)
/-- The same for the record, by number. -/
inductive Covered | masked | bare | solved | answers (oracle points : ℕ) | oracle (veil : Veil) | late (q : ℕ)
def Cover.record : Cover → Covered
  | masked => .masked | bare => .bare | solved => .solved | answers o z => .answers o.id z.id | copy z => .answers KL.copy z.id
  | late q => .late q.id
/-- In a late claim, masks are long. -/
def Cover.modulo : Cover → Option Leaf → Cover | masked, some q => late q | c, _ => c
/-- Arrays that are sent, opened or made; steps that are hashed; hash calls of verifier and prover, but for one a random string;
these strings; places opened of the first table and of the second or a copy; all risks after work, in units of 2 ^ -200. -/
structure Counts where
  (numbers : ℕ := 0) (moves : ℕ := 0) (asks : ℕ := 0) (effort : ℕ := 0) (strings : ℕ := 0) (first : ℕ := 0) (second : ℕ := 0)
  (spent : ℕ := 0)
def Counts.after (c : Counts) (work : ℕ) : Step → Counts
  | .draw => { c with moves := c.moves + 1, asks := c.asks + 5, effort := c.effort + (2 ^ (work + 9) + 4) }
  | .send .. => { c with moves := c.moves + 1 }
  | .commit _ n .. => { c with moves := c.moves + 1, asks := c.asks + 2, effort := c.effort + (41 * n + 2) }
  | .query _ o _ t .. => { c with moves := c.moves + 1, asks := c.asks + (46 * (t + 1) + 1), effort := c.effort + 1
                                  first := c.first + if o = 1 then t + 1 else 0
                                  second := c.second + if o = 6 ∨ o = 8 then t + 1 else 0 }
  | _ => c
def inUnits (risk : ℚ≥0) : ℕ := ⌈risk * 2 ^ 200⌉₊
def Counts.run (c : Counts) (work n : ℕ) (risk : ℚ≥0) : Counts :=
  { c with strings := c.strings + n, spent := c.spent + ceilDiv (inUnits risk) (2 ^ work) }
/-- The messages of a bare sum-check, and the numbers and arrays that they follow from. -/
structure Vouched where (numbers : List (List (List ℕ))) (read : List (List Leaf)) (said : List Leaf)
/-- For the test of what hides the messages (Protocol/ForProofs/Veils), newest first: the steps that are hashed,
those ahead of the delegation point, covers, the array that was made last, that ahead of each answer
or the prime of a late message, and all primes. -/
structure Record where
  (said ahead : List Step := []) (covers : List (ℕ × Covered) := []) (made : Option (ℕ × Made) := none)
  (points : List (ℕ × ℕ × Made) := []) (primes : List (ℕ × Made) := []) (vouched : List Vouched := [])
def Record.make (r : Record) (x : ℕ × Made) : Record :=
  { r with made := x, primes := if x.2 = .prime then x :: r.primes else r.primes }
def Record.after (r : Record) : Step → Record | .define .. | .ghost .. => r | x => { r with said := x :: r.said }
def Record.cover (r : Record) (id : ℕ) (x : Covered) : Record :=
  let made := match x with | .answers .. => r.made.toList | .late q => r.primes.filter (·.1 = q) | _ => []
  { r with covers := (id, x) :: r.covers, points := made.map (id, ·) ++ r.points }
end Readable
