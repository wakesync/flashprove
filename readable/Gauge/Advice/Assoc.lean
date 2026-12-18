-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for sorting and for lists of pairs. -/
import Gauge.Advice.Lists
import Protocol.ForProofs.Lists
set_option linter.unusedSectionVars false
namespace Readable.Advised
variable [Setting] {ω : World} {α β κ : Type} [Sem α β] [Sem κ κ] [Same κ]
@[denA] theorem den_sortBy {l : List α} {m r s} : den ω l m → den ω r s → den ω (l.sortBy r) (m.sortBy s) := fun h f => by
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
@[denA] theorem den_assoc {l : List (κ × α)} {m} : den ω l m → den ω (Assoc.mk l) (Assoc.mk m) := id
@[denA] theorem den_assocList : den ω s t → den ω s.toList t.toList := id
@[denA] theorem den_assocIsEmpty : den ω s t → den ω s.isEmpty t.isEmpty := den_isEmpty
@[denA] theorem den_keys : den ω s t → den ω s.keys t.keys := den_map fun _ _ _ _ => den_fst
@[denA] theorem den_values : den ω s t → den ω s.values t.values := den_map fun _ _ _ _ => den_snd
variable [DecidableEq κ]
@[denA] theorem den_assocGet? : den ω s t → den ω s[k]? t[k]? := den_lookup
@[denA] theorem den_assocGetD : den ω s t → den ω a b → den ω (s.getD k a) (t.getD k b) := fun h => den_optionGetD (den_lookup h)
@[denA] theorem den_assocGet! [Inhabited α] [Inhabited β] [Defaults α] : den ω s t → den ω s[k]! t[k]! := fun h => by
  have := den_assocGet? (k := k) h
  show den ω (match s[k]? with | some e => e | none => _) (match t[k]? with | some e => e | none => _)
  generalize s[k]? = x, t[k]? = y at this; cases this; exacts [‹_›, den_default]
@[denA] theorem den_contains : den ω s t → den ω (s.contains k) (t.contains k) := fun h => den_isSome (den_lookup h)
@[denA] theorem den_assocErase : den ω s t → den ω (s.erase k) (t.erase k) := den_filter fun _ _ _ _ e => congrArg (decide <| · ≠ k) (den_eq e.1)
@[denA] theorem den_assocInsert : den ω s t → den ω a b → den ω (s.insert k a) (t.insert k b) := fun h a => .cons ⟨den_refl .., a⟩ (den_assocErase h)
@[denA] theorem den_assocAlter {f g} : den ω s t → den ω f g → den ω (s.alter k f) (t.alter k g) := fun h f =>
  den_elim (den_app f (den_assocGet? h)) (den_assocErase h) fun _ l _ _ => den_assocInsert (Sem.mono l h)
end Readable.Advised
