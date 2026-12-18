-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.CoreScales
import Proofs.Tie.Base

open scoped Proofs.Conditions

/-! The word for scales follows the file of constants. -/

namespace Proofs.Tie
open Statements KL.Dsl

theorem dups {l : List String} (e : l.eraseDups = []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact absurd (List.mem_eraseDups.2 (.head l) : a ∈ (a :: l).eraseDups) (e ▸ nofun)

theorem given_iff {c : Value} {files : List (String × Value)} : (c.keys.flatMap fun d => ((files.lookup d).elim [] (·.fields)).map fun x => (s!"{d}/{KL.Dsl.unmarked x.1}", x)).any (.atom (.text "private") ∈ ·.2.2.parts) = true ↔
    ∃ d, .atom (.file d) ∈ c.parts ∧ ∃ name entries, files.lookup d = some (.node name entries) ∧ ∃ key x, (key, x) ∈ entries ∧ .atom (.text "private") ∈ x.parts := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, a, b⟩
    obtain ⟨d, u, a⟩ := List.mem_flatMap.1 a
    obtain ⟨⟨key, x⟩, v, rfl⟩ := List.mem_map.1 a
    obtain ⟨p, q, r⟩ := List.mem_filterMap.1 u
    have : p = .atom (.file d) := by split at r <;> cases r; rfl
    subst this
    cases e : files.lookup d with
    | none => rw [e] at v; cases v
    | some w => rw [e] at v; cases w <;> first | exact ⟨d, q, _, _, e, key, x, v, of_decide_eq_true b⟩ | cases v
  · rintro ⟨d, q, name, entries, e, key, x, v, b⟩
    exact ⟨_, List.mem_flatMap.2 ⟨d, List.mem_filterMap.2 ⟨_, q, rfl⟩, List.mem_map.2 ⟨(key, x), by rw [e]; exact v, rfl⟩⟩, decide_eq_true b⟩

theorem scales_of {m : Model} {files} (fine : m.faults files = []) : m.field "scales" = .secret ↔
    ∃ d, .atom (.file d) ∈ (m.field "constants").parts ∧ ∃ name entries, files.lookup d = some (.node name entries) ∧ ∃ key x, (key, x) ∈ entries ∧ .atom (.text "private") ∈ x.parts := by
  have two {α} {p q : Prop} [Decidable p] [Decidable q] {a : α} {l : List String} {f : String → α} {r : List α} (h : (if p then [a] else if q then l.eraseDups.map f else r) = []) (n : q → l ≠ []) : r = [] := by
    split at h; · cases h
    split at h; exacts [(n ‹_› (dups (List.map_eq_nil_iff.1 h))).elim, h]
  have k := two fine id
  replace k := (List.append_eq_nil_iff.1 k).1
  replace k := (List.append_eq_nil_iff.1 k).2
  rw [← given_iff]
  by_contra no
  rw [if_neg fun e => no (iff_of_eq e).symm] at k; cases k

theorem _root_.Proved.scalesArePrivateAsWritten : delta% Statements.Goal.scalesArePrivateAsWritten := by
  intro pp s family m
  obtain ⟨_, is⟩ := Front.description_exists pp.passes
  obtain ⟨key, -, _, _, _, _, tie⟩ := tied pp.passes is 0
  have c := tie.checked.1 rfl
  refine scales_of ?_
  rw [show s.contents = _ from contents_eq pp.passes key]
  unfold Spec.check at c
  split at c; swap; · cases c
  rename_i z
  have z := (List.append_eq_nil_iff.1 z).1
  unfold Spec.faults at z
  split at z; · cases z
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at z
  exact z.1.1.1.2 family m

end Proofs.Tie
