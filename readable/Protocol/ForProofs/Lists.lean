-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sorting and maps, in forms that Lean's kernel can run. -/
import KL.Ops
namespace Readable

def _root_.List.sortBy {α : Type} (l : List α) (le : α → α → Bool := by exact fun a b => a ≤ b) : List α :=
  l.insertionSort (le · ·)
structure Assoc (α β : Type) where
  toList : List (α × β) := []
deriving Inhabited
namespace Assoc
variable {α β : Type} [DecidableEq α] (m : Assoc α β)
instance : GetElem? (Assoc α β) α β fun m a => (m.toList.lookup a).isSome where
  getElem m a h := (m.toList.lookup a).get h
  getElem? m a := m.toList.lookup a
def getD (a : α) (b : β) : β := m[a]?.getD b
def contains (a : α) : Bool := m[a]?.isSome
def erase (a : α) : Assoc α β := ⟨m.toList.filter (·.1 ≠ a)⟩
def insert (a : α) (b : β) : Assoc α β := ⟨(a, b) :: (m.erase a).toList⟩
def alter (a : α) (f : Option β → Option β) : Assoc α β := (f m[a]?).elim (m.erase a) (m.insert a)
def isEmpty : Bool := m.toList.isEmpty
def keys : List α := m.toList.map (·.1)
def values : List β := m.toList.map (·.2)
end Assoc
end Readable
