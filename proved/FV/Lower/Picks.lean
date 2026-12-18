-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A public table with one 1 in each row, as a job for each run of rows whose places rise evenly. -/
import FV.Lower.Job
namespace FV.Low.Picks

/-- Row first + t has its 1 at start + step * t, for t ≤ top. -/
structure Run where
  (first top start step : ℕ)
def Run.pairs (r : Run) : List (ℕ × ℕ) := (List.range (r.top + 1)).map fun t => (r.first + t, r.start + r.step * t)
def Run.job (r : Run) : Job := let t : KL.Var := ⟨r.top, 0⟩
  ⟨1, if r.top = 0 then [] else [t], [.var t 1 r.first, .var t r.step r.start], []⟩

/-- A choice: each run is as long as it can be. -/
def runs (last : ℕ) (places : Array ℕ) : List Run := List.reverse <| (List.range (last + 1)).foldl (init := []) fun done row =>
  let place := places.getD row 0
  match done with
  | [] => [⟨row, 0, place, 0⟩]
  | r :: rest =>
    if r.top = 0 ∧ r.start ≤ place then ⟨r.first, 1, r.start, place - r.start⟩ :: rest
    else if place = r.start + r.step * (r.top + 1) then { r with top := r.top + 1 } :: rest
    else ⟨row, 0, place, 0⟩ :: done

def jobs (last : ℕ) (places : Array ℕ) : M (List Job) := do
  let all := runs last places
  need (all.flatMap Run.pairs = (List.range (last + 1)).map fun row => (row, places.getD row 0)) "the runs aren't the table"
  pure (all.map Run.job)
end FV.Low.Picks
