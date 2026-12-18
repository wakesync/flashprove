-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Derive
import Proofs.Earlier.Core

/-! Resolved texts depend on the committed parts alone. -/

namespace Proofs.Pair
open Statements KL KL.Dsl

theorem lookup_kept {c : List (String × Value)} {n} : ∀ {names : List String}, n ∈ names → (names.filterMap fun name => (c.lookup name).map (name, ·)).lookup n = c.lookup n
  | a :: l, m => by
    by_cases e : n = a
    · subst e
      cases k : c.lookup n with
      | some v => simp [k]
      | none =>
        rw [List.lookup_eq_none_iff]
        intro p u; obtain ⟨b, -, z⟩ := List.mem_filterMap.1 u; obtain ⟨v, y, rfl⟩ := Option.map_eq_some_iff.1 z
        simp only [bne_iff_ne]; rintro rfl; rw [k] at y; cases y
    · have := lookup_kept (c := c) ((List.mem_cons.1 m).resolve_left e)
      cases k : c.lookup a <;> simp [List.filterMap_cons, k, List.lookup_cons, this, beq_false_of_ne e]

/-- The text at a variant. -/
abbrev textAt (s : Statements.Spec) (k : Option ℕ) : Dsl.Spec := Dsl.Spec.resolved { s.inner with proves := k } s.contents

variable {s s' : Statements.Spec} {g} (same : s.part g = s'.part g)
include same

theorem part_text : s.families = s'.families ∧ s.requires = s'.requires ∧ (g = .constraints → s.inner.blocks = s'.inner.blocks) :=
  ⟨congrArg (·.families) same, congrArg (·.requires) same, fun y => by subst y; exact congrArg (·.blocks) same⟩

theorem part_lookup {x : Value} {d} (e : .atom (.file d) ∈ x.parts) (m : (∃ f ∈ s.families, ∃ y ∈ f.fields ++ f.variants.flatten, y.2 = x) ∨ g = .constraints ∧ ∃ b ∈ s.inner.blocks, b.tokenizer = x) :
    s.contents.lookup d = s'.contents.lookup d := by
  have c := congrArg (·.contents.lookup d) same
  obtain ⟨a, -, b⟩ := part_text same
  cases g <;> simp only [Statements.Spec.part, ← a] at c <;> (try rw [← b rfl] at c) <;> rwa [lookup_kept, lookup_kept] at c <;> refine List.mem_filterMap.2 ⟨_, List.mem_flatMap.2 ⟨x, ?_, e⟩, rfl⟩ <;>
    exact List.mem_append.2 (m.imp (fun ⟨f, u, y, v, w⟩ => List.mem_flatMap.2 ⟨f, u, List.mem_map.2 ⟨y, v, w⟩⟩) fun ⟨y, t, u, v⟩ => by cases y <;> exact List.mem_map.2 ⟨t, u, v⟩)

theorem families_at (k) : (textAt s k).families = (textAt s' k).families := by
  show List.map _ (List.map _ s.families) = List.map _ (List.map _ s'.families)
  rw [← (part_text same).1]; refine congrArg _ (List.map_congr_left fun f m => ?_)
  have key (y) (u : y ∈ (Option.elim k f f.variant).fields) (d) (e : .atom (.file d) ∈ y.2.parts) : s.contents.lookup d = s'.contents.lookup d := by
    refine part_lookup same e (.inl ⟨f, m, y, ?_, rfl⟩)
    obtain _ | k := k; · exact List.mem_append_left _ u
    refine List.mem_append.2 ((List.mem_append.1 u).imp_right fun v => ?_)
    cases z : f.variants[k]? <;> simp only [List.getD, z, Option.getD] at v; · cases v
    exact List.mem_flatten.2 ⟨_, List.mem_of_getElem? z, v⟩
  unfold Model.filled; dsimp only; congr 1; refine List.map_congr_left fun x y => ?_
  rw [Value.stacked_congr _ (key x (List.mem_filter.1 y).1), Value.filled_congr _ (key x (List.mem_filter.1 y).1)]

theorem model_at (k) : (textAt s k).modelAlone = (textAt s' k).modelAlone :=
  congrArg₂ (fun a b => ({ families := a, requires := b } : Dsl.Spec)) (families_at same k) (part_text same).2.1

omit same in
theorem whole_at (same : s.part .constraints = s'.part .constraints) (k) : textAt s k = textAt s' k := by
  have blocks : (textAt s k).blocks = (textAt s' k).blocks := by
    show List.map _ s.inner.blocks = List.map _ s'.inner.blocks
    rw [← (part_text same).2.2 rfl]
    refine List.map_congr_left fun b m => ?_
    exact congrArg (fun t => { b with tokenizer := t }) (Value.filled_congr _ fun d e => part_lookup same e (.inr ⟨rfl, b, m, rfl⟩))
  exact (congrArg₂ (fun (a : Dsl.Spec) b => { a with blocks := b }) (model_at same k) blocks :)

omit same in
theorem no_variants (none : ∀ x ∈ s.families, x.variants = []) (k k') : textAt s k = textAt s k' := by
  have (k : Option ℕ) : ∀ f ∈ s.families, k.elim f f.variant = f := fun f m => by
    obtain _ | k := k; · rfl
    obtain ⟨_, _, _, _⟩ := f; cases none _ m; simp [Model.variant]
  unfold textAt Spec.resolved Spec.filled; dsimp only; congr 2
  exact List.map_congr_left fun f m => by rw [this k f m, this k' f m]

end Proofs.Pair
