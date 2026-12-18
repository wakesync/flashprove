-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for sorting and for lists of pairs. -/
import Direct.Lists
import Protocol.ForProofs.Lists
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
namespace Assoc
variable {κ α : Type} [DecidableEq κ] (s : Assoc κ α) (k j : κ)
instance : CoeFun (Assoc κ α) fun _ => κ → Option α := ⟨fun s k => s[k]?⟩
theorem get?_def : s[k]? = s.toList.lookup k := rfl
@[simp] theorem get?_empty : (⟨[]⟩ : Assoc κ α)[k]? = none := rfl
@[simp] theorem get?_erase : (s.erase k)[j]? = if j = k then none else s[j]? := by
  obtain ⟨l⟩ := s; simp only [get?_def, erase]
  induction l with
  | nil => simp
  | cons a l ih => obtain ⟨a, b⟩ := a; grind
@[simp] theorem get?_insert (a) : (s.insert k a)[j]? = if j = k then some a else s[j]? := by
  have := s.get?_erase k j; simp only [get?_def, insert] at *; grind
@[simp] theorem get?_alter (f) : (s.alter k f)[j]? = if j = k then f s[k]? else s[j]? := by
  unfold alter; cases f s[k]? <;> simp
theorem isEmpty_iff : s.isEmpty ↔ ∀ k : κ, s[k]? = none := by
  obtain ⟨_ | ⟨⟨a, b⟩, l⟩⟩ := s <;> simp [isEmpty]
  exact ⟨a, by simp [get?_def]⟩
end Assoc
namespace Direct
variable [Setting] {ω : World} {α β κ : Type} [Sem α β] [Sem κ κ] [Same κ]
@[den] theorem den_sortBy {l : List α} {m r s} : den ω l m → den ω r s → den ω (l.sortBy r) (m.sortBy s) := fun h f => by
  induction h with
  | nil => exact .nil
  | @cons _ _ l m e _ ih =>
    show den ω ((l.sortBy r).orderedInsert (r · ·) _) ((m.sortBy s).orderedInsert (s · ·) _)
    generalize l.sortBy r = x, m.sortBy s = y at ih
    induction ih with
    | nil => exact .cons e .nil
    | cons d t ih => exact den_ite' (congrArg (· = true) (f _ le_rfl _ _ e _ le_rfl _ _ d)) (.cons e (.cons d t)) (.cons d ih)
instance : Sem (Assoc κ α) (Assoc κ β) := ⟨fun ω a b => den ω a.toList b.toList, Sem.mono⟩
instance {α} [Sem α α] [Same α] : Same (Assoc κ α) := ⟨fun {_ a b} => (Same.iff (α := List (κ × α))).trans (by cases a; cases b; simp)⟩
instance : Defaults (Assoc κ α) := ⟨fun _ => .nil⟩
variable {s : Assoc κ α} {t : Assoc κ β} {k : κ} {a : α} {b : β}
@[den] theorem den_assoc {l : List (κ × α)} {m} : den ω l m → den ω (Assoc.mk l) (Assoc.mk m) := id
@[den] theorem den_assocList : den ω s t → den ω s.toList t.toList := id
@[den] theorem den_assocIsEmpty : den ω s t → den ω s.isEmpty t.isEmpty := den_isEmpty
@[den] theorem den_keys : den ω s t → den ω s.keys t.keys := den_map fun _ _ _ _ => den_fst
@[den] theorem den_values : den ω s t → den ω s.values t.values := den_map fun _ _ _ _ => den_snd
variable [DecidableEq κ]
@[den] theorem den_assocGet? : den ω s t → den ω s[k]? t[k]? := den_lookup
@[den] theorem den_assocGetD : den ω s t → den ω a b → den ω (s.getD k a) (t.getD k b) := fun h => den_optionGetD (den_lookup h)
@[den] theorem den_assocGet! [Inhabited α] [Inhabited β] [Defaults α] : den ω s t → den ω s[k]! t[k]! := fun h => by
  have := den_assocGet? (k := k) h
  show den ω (match s[k]? with | some e => e | none => _) (match t[k]? with | some e => e | none => _)
  generalize s[k]? = x, t[k]? = y at this; cases this; exacts [‹_›, den_default]
@[den] theorem den_contains : den ω s t → den ω (s.contains k) (t.contains k) := fun h => den_isSome (den_lookup h)
@[den] theorem den_assocErase : den ω s t → den ω (s.erase k) (t.erase k) := den_filter fun _ _ _ _ e => congrArg (decide <| · ≠ k) (den_eq e.1)
@[den] theorem den_assocInsert : den ω s t → den ω a b → den ω (s.insert k a) (t.insert k b) := fun h a => .cons ⟨den_refl .., a⟩ (den_assocErase h)
@[den] theorem den_assocAlter {f g} : den ω s t → den ω f g → den ω (s.alter k f) (t.alter k g) := fun h f =>
  den_elim (den_app f (den_assocGet? h)) (den_assocErase h) fun _ l _ _ => den_assocInsert (Sem.mono l h)
end Direct
end Readable
