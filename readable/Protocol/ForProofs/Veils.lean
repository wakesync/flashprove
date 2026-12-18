-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The test that masks and random coefficients hide all that is sent and opened. -/
import Protocol.Key
namespace Readable
open KL List

/-- Answers with oracle and points, openings with oracle and number of positions, oracles with rows and veil, the arrays that
were made ahead of answers, and what only the last checks read. -/
structure Shown where
  (answers opened : List (ℕ × ℕ × ℕ)) (oracles : List (ℕ × ℕ × Veil)) (points : List (ℕ × ℕ × Made)) (revealed : List ℕ)
namespace Shown
variable (x : Shown)
/-- The points lie outside the code's. -/
def outside (wide : Bool) (points : ℕ) : Made → Bool
  | .far _ => wide ∧ points = 2 | .many g n => wide ∧ g ≠ 0 ∧ points ≤ n | .ext n => !wide ∧ points ≤ n | _ => false
/-- A message and its cover. A copy has so many rows. Only a batch, which has none, has late messages: in G they are pairs. -/
def message (copyRows id : ℕ) (s : List ℕ) : Covered → Bool
  | .masked => volume s ≤ 2 ^ 64 ∧ (width id ≠ 16 → s = [s.headD 0, 1] ∧ s.headD 0 < 2 ^ 21)
  | .bare => true
  | .solved => id ∈ x.revealed
  | .answers f z => width id = width f ∧ ∃ q ∈ x.points.lookup id, q.1 = z ∧ if f = copy then s = [1, copyRows - 1] else
      ∃ o ∈ x.oracles.lookup f, outside (width f = 16) o.2.points q.2 ∧ s.headD 0 < 2 ^ 64 ∧
        s = if width f = 16 then [o.2.points - 1, o.1 - 1] else [(if o.1 = 16 then 7 else o.2.points * o.1) - 1, 1]
  | .late q => (s.headD 0 < 2 ^ 21 ∧ copyRows = 0) ∧ if width id ≠ 16 then s = [s.headD 0, 1] ∧ q = dom else
      s = [s.headD 0] ∧ x.points.lookup id = some (q, .prime)
  | .oracle _ => false
/-- An oracle is opened, and its random coefficients outnumber what it shows, by 2 if leaves have no salt (rule ≠ 0). Then each
leaf ends in covered entries. Answers and columns of uniform rows wait for the last checks. A folded tree counts in sixteens. -/
def oracle (f n rows rule : ℕ) (v : Veil) : Bool :=
  let answers := x.answers.filter (·.2.1 = f); let opened := x.opened.filter (·.2.1 = f); let spare := if rule = 0 then 0 else 2
  let asked := (opened.map (·.2.2)).sum + spare
  (0 < v.tails ∧ v.tails ≤ v.length ∧ v.tails * rows ≤ 2 ^ 64 ∧ opened ≠ []) ∧ (rule ∈ [0, 1, 16] ∧ (rule ≠ 0 → n ≤ 2 ^ 31)) ∧
  (v.uniform.1 < v.uniform.2 → ∀ q ∈ answers ++ opened, q.1 ∈ x.revealed) ∧ if width f = 16 then
    (2 ≤ v.points ∧ v.uniform.1 ≤ v.uniform.2 ∧ v.uniform.2 + (if rule = 0 then 0 else 3) ≤ rows) ∧
    if v.skip = 0 then v.points * answers.length + asked ≤ v.tails else v.skip + v.points * answers.length ≤ v.tails ∧
    asked ≤ v.skip
  else (v.uniform.2 = 0 ∧ 1 ≤ v.points ∧ v.length ≤ 2 ^ 32 ∧ answers.length ≤ 1 ∧ 6 < rows) ∧
    if rows = 16 then asked ≤ v.skip ∧ v.skip + 2 * v.points ≤ v.tails ∧ v.tails ≤ 2 ^ 31
    else v.skip = 0 ∧ 2 * v.points + asked + 2 ≤ v.tails
def fits (copyRows : ℕ) : Step × ℕ × Covered → Bool
  | (.send id s, i, c) => id = i ∧ id < 2 ^ 34 ∧ x.message copyRows id s c
  | (.commit f n rows rule, i, .oracle v) => f = i ∧ f < 2 ^ 34 ∧ x.oracle f n rows rule v
  | _ => false
end Shown
def Step.speaks : Step → Bool | .send .. | .commit .. => true | _ => false
def shownBy (said : List Step) (covers : List (ℕ × Covered)) : List (ℕ × ℕ × Made) → List ℕ → Shown := .mk
  (covers.filterMap fun | (id, .answers f z) => some (id, f, z) | _ => none)
  (said.filterMap fun | .query id f _ t .. => some (id, f, t + 1) | _ => none)
  (((said.filter (·.speaks)).zip covers).filterMap fun | (.commit f _ rows _, _, .oracle v) => some (f, rows, v) | _ => none)
/-- tie has the answers of a copy, and the first table may show at so many places. -/
def Program.hides (P : Program) (tie : List (ℕ × ℕ × ℕ)) (copyRows places : ℕ) : Bool :=
  let said := P.record.said.reverse; let covers := P.record.covers.reverse; let spoken := said.filter (·.speaks)
  let x := shownBy said covers P.record.points P.revealed
  let primes := (covers.filterMap fun | (_, .late q) => some q | _ => none).dedup
  (spoken.length = covers.length ∧ covers.length ≤ 2 ^ 22 ∧ primes.length ≤ 2 ^ 12) ∧
  (spoken.zip covers).all (x.fits copyRows) ∧ (∀ q ∈ x.opened, width q.1 = 16) ∧
  x.answers.filter (·.2.1 = copy) = tie ∧ ((x.opened.filter (·.2.1 = KL.given)).map (·.2.2)).sum ≤ places ∧
  P.record.ahead.all fun | .send id _ | .query id .. => id ∉ P.revealed | _ => true
def Committed.hides (C : Committed) : Bool := let rows := C.rows + C.spare
  (0 < C.skipped ∧ C.skipped + 2 ≤ C.tails ∧ C.tails * rows ≤ 2 ^ 64) ∧
  ∀ P ∈ [C.commit, C.link], P.hides [(P.result.2, copy, P.result.1)] rows C.skipped
/-- **All that a key's programs show is hidden.** -/
def Key.hides (K : Key) : Bool := K.weights.hides ∧ K.safeguard.hides ∧ K.batch.hides [] 0 K.weights.skipped
end Readable
