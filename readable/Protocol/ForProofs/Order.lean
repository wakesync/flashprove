-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tests on the order of stages. -/
import Protocol.Schedule
import KL.TenLimits
namespace Readable.Model
open List

/-- The numbers of a table and of what its constraints read, and whether these have no other axes than it. -/
structure Reader where
  (id : ℕ) (hashed : Bool) (reads : List ℕ) (inPlace : Bool)
def reader [Outline] (t : Ruled) : Reader := let all := t.rules ++ t.wholes.map fun x => (x.1 : Tensor)
  ⟨t.table.id, t.table.hashed, all.flatMap (·.reads), t.card = card ∧ all.all (within ·.axes t.axes)⟩
/-- The tables that get a root, those that close, and what the other constraints and the outputs read. -/
def Planned.numbers [Outline] (x : Planned) : List ℕ × List Reader × List ℕ :=
  ((x.lasting ++ x.hashed).map (·.id), x.closing.map reader,
  (x.due ++ x.outputs.flatMap (·.parts.map (·.2.2))).flatMap (·.reads))
/-- All that a stage reads is fixed by its root A: weights (numbers under first), hashed tables, and prescribed ones, which read
these and older ones. What a closing prescribed table reads stays open for its copy. -/
def inOrder (first : ℕ) (hashed : List ℕ) : List (List ℕ × List Reader × List ℕ) → Bool
  | [] => true
  | (new, closing, reads) :: later =>
    let hashed := new ++ hashed; let newest := (hashed ++ closing.map (·.id)).foldl max 0
    let staying := (later.flatMap (·.2.1)).filter (·.id ≤ newest); let all := closing ++ staying
    hashed.isPerm ((all.filter (·.hashed)).map (·.id)) ∧ (∀ i ∈ reads, i < first ∨ i ∈ all.map (·.id)) ∧
      (∀ t ∈ all, ∀ i ∈ t.reads, i < first ∨ ∃ u ∈ all, u.id = i ∧ (u.hashed ∨ i ≤ t.id)) ∧
      (∀ t ∈ closing, first ≤ t.id ∧ t.inPlace ∧ ∀ i ∈ t.reads, i < first ∨ i = t.id ∨ i ∈ staying.map (·.id)) ∧
      inOrder first (hashed.removeAll (closing.map (·.id))) later
/-- With a stage for each layer, all stages up to the head's first count clamps. -/
def counted [M : Model] : Bool := dims.heads ∣ 8 ∧ ∀ k < layers + 2, ∃ q ∈ KL.Ten.sites M.settings,
  KL.Ten.wordOf true q = k ∧ (KL.Ten.site M.settings q.1 q.2).base ≠ 1
end Readable.Model
