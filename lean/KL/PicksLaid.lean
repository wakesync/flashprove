-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PicksLaid.lean: large maps are checked row by row, as lists. -/
import KL.NemRules
import KL.MambaRules
import KL.ModelBlank
import KL.BridgeOk
import KL.Picks
namespace KL.Maps
open Spec Ends KL.Bridge
def Pick.listed (q : Pick) : Array ℕ := Array.ofFn (n := q.rows + 1) (q.target ·)
def Pick.lies (part : KL.Part) (data : List (ℕ × Datum)) (q : Pick) (id : ℕ) : Bool := part.data.lookup id = some [q.rows, q.columns] && match data.lookup id with | some (.pick a) => a == q.listed | _ => false
/-- Where the file has each map. -/
def Pick.place (part : KL.Part) (data : List (ℕ × Datum)) (q : Pick) : ℕ := ((data.map (·.1)).find? (q.lies part data)).getD 0
def found (part : KL.Part) (data : List (ℕ × Datum)) (l : List Pick) : Free := l.map fun q => (q.name, q.place part data, [⟨q.rows, 0⟩, ⟨q.columns, 1⟩])
theorem publicOf_at {part data id x} (h : data.lookup id = some x) : (publicOf part data)[id]? = some (x.shown ((part.data.lookup id).getD [])) := by
  have k (f : ℕ → Even.Shown) (l : List (ℕ × Datum)) (P : Even.Public) (h : id ∈ l.map (·.1) ∨ P[id]? = some (f id)) : (l.foldl (fun P q => P.insert q.1 (f q.1)) P)[id]? = some (f id) := by
    induction l generalizing P with
    | nil => simpa using h
    | cons q l ih =>
      refine ih _ ?_
      rw [Std.HashMap.getElem?_insert]; by_cases c : q.1 = id; · simp [c]
      simpa [c, Ne.symm c] using h
  have := k (fun j => ((data.lookup j).getD (.dense #[])).shown ((part.data.lookup j).getD [])) data {} (.inl (by obtain ⟨_, _, c, -⟩ := List.lookup_eq_some_iff.1 h; simp [c]))
  rwa [h] at this
theorem Pick.gives {p} [Big p] {σ : Leaves (ZMod p)} {part data id} {q : Pick} (pr : 2 < p) (h : Even.Pub σ (publicOf part data)) (c : q.lies part data id) : ∀ l, In l q.datum.2.1 → σ id l = q.datum.2.2 l ∧ 2 * |q.datum.2.2 l| < p := by
  simp only [Pick.lies, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨s, c⟩ := c
  split at c; swap; · cases c
  rename_i a k
  rintro _ (_ | ⟨h1, _ | ⟨h2, _ | _⟩⟩)
  refine ⟨?_, by simp only [Pick.datum]; split_ifs <;> simp <;> omega⟩
  rw [h _ _ (publicOf_at k), s, eq_of_beq c]
  simp [Datum.shown, Datum.val, Pick.datum, Pick.listed, flat, volume, h1, h2, Nat.lt_succ_of_le h1]
theorem Pick.hot {p} [Big p] {σ : Leaves (ZMod p)} {part data id} {q : Pick} (h : Even.Pub σ (publicOf part data)) (c : q.lies part data id) (a x y) : σ id [a, x] * σ id [a, y] = (if x = y then 1 else 0) * σ id [a, y] := by
  simp only [Pick.lies, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨s, c⟩ := c
  split at c; swap; · cases c
  rename_i l k
  rw [h _ _ (publicOf_at k), s]
  simp only [Datum.shown, Datum.val, Option.getD_some, List.dropLast, List.getLastD_cons, List.getLastD_nil, show ∀ n a x, flat [n] [a, x] = flat [n] [a] from fun _ _ _ => rfl]
  by_cases q : x = y; · subst q; split_ifs <;> simp_all
  split_ifs <;> first | (exfalso; omega) | simp
end KL.Maps
