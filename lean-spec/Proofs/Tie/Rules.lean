-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.ReadWire

/-! The decoding rules of a text, and the scores that they permit. -/

namespace Proofs.Tie
open KL KL.Eval KL.Dsl

def IsRule (spec : Spec) (D : Scored) : Prop := ∃ B ∈ spec.blocks, ∃ name, (name, D.written) ∈ B.items

theorem level_back (l : List (Option ℕ)) : (l.map (·.elim (Value.word "any") (.int ·))).map (fun y : Value => if y.isWord "any" then none else some y.number) = l := by
  rw [List.map_map]; exact (List.map_congr_left fun x _ => by cases x <;> rfl).trans (List.map_id l)
theorem item_written (K : Eval.Shelf) (x b) (D : Scored) : K.item x b D.written = .scored D :=
  congrArg Constraint.scored (congr (congrArg (Scored.mk _ _ _ _ _) (level_back _)) (level_back _))
theorem level_mem {grid : List ℕ} {i} {l : List (Option ℕ)} (m : grid[i]? ∈ l) : levelAt grid i ∈ l.map (·.elim (Value.word "any") (.int ·)) := List.mem_map_of_mem m

variable {E X ex tokens} {spec : Spec} (h : sits E X ex tokens spec)
include h

theorem rule_iff {g D} : IsRule spec D ↔ ∃ B ∈ spec.blocksIn g, ∃ n, (n, .scored D) ∈ B.items := by
  obtain ⟨-, -, each, -⟩ := of_decide_eq_true h
  refine ⟨fun ⟨t, u, n, k⟩ => ⟨_, List.mem_map_of_mem u, n, List.mem_map.2 ⟨_, k, congrArg (Prod.mk n) (item_written _ _ _ D)⟩⟩, fun ⟨_, u₀, n, k⟩ => ?_⟩
  obtain ⟨t, u, rfl⟩ := List.mem_map.1 u₀
  obtain ⟨y, k, e⟩ := List.mem_map.1 k; replace e := (Prod.mk.inj e).2
  have v := (of_decide_eq_true ((of_decide_eq_true (each t u)).1 y k)).1
  refine ⟨t, u, y.1, ?_⟩
  obtain z | ⟨_, _, z⟩ | ⟨_, _, z⟩ | ⟨c, z, -⟩ := item_cases spec.shelf (spec.guards.place spec.vocab y.1) y.2 <;> rw [z] at e v <;> cases e
  have : y.2 = D.written := (of_decide_eq_true v).trans (by simp [Constraint.written, Scored.written])
  exact this ▸ k

theorem some_rule {y} (k : y ∈ spec.ofKind ["Scored"]) : ∃ D, IsRule spec D ∧ y.2 = D.written := by
  obtain ⟨-, -, each, -⟩ := of_decide_eq_true h
  obtain ⟨k, z⟩ := List.mem_filter.1 k; obtain ⟨t, u, k⟩ := List.mem_flatMap.1 k
  have v := (of_decide_eq_true ((of_decide_eq_true (each t u)).1 y k)).1
  have nm := item_name v ⟨0, 0⟩ "Scored"
  generalize spec.shelf.item _ _ y.2 = c at v nm
  replace z : ["Scored"].any y.2.isNode = true := z
  rw [List.any_cons, nm] at z
  cases c <;> try simp [Constraint.name] at z
  rename_i D
  have : y.2 = D.written := (of_decide_eq_true v).trans (by simp [Constraint.written, Scored.written])
  exact ⟨D, ⟨t, u, y.1, this ▸ k⟩, this⟩

theorem no_rule : (¬ ∃ D, IsRule spec D) ↔ spec.ofKind ["Scored"] = [] :=
  ⟨fun no => List.eq_nil_iff_forall_not_mem.2 fun _ k => no ((some_rule h k).imp fun _ => And.left),
    fun e ⟨D, t, u, n, k⟩ => List.eq_nil_iff_forall_not_mem.1 e (n, D.written) (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨t, u, k⟩, rfl⟩)⟩

/-- The rules permit what the key lists. -/
theorem permits_iff (R : Run) {r : Ends.Request} : (r.scoreClass < 42 ∧ (∀ D, IsRule spec D → D.Permits (.ofWire r)) ∧ ((¬ ∃ D, IsRule spec D) → r.scoreClass = 20 ∧ r.temperature = 0)) ↔
    spec.decoding.lists r.scoreClass ∧ r.temperature ≤ spec.decoding.hottest := by
  refine ⟨fun ⟨few, all, bare⟩ => ?_, fun l => ⟨(of_decide_eq_true l.1).1, fun D k => let ⟨B, u, n, k⟩ := (rule_iff h (g := 0)).1 k; (scored_in (R := R) h l).1 B u n D k, fun no => ?_⟩⟩
  · cases e : spec.ofKind ["Scored"]
    · obtain ⟨a, b⟩ := bare ((no_rule h).2 e)
      rw [a, b]; exact ⟨by simp [Decoding.lists, Decoding.levels, Spec.decoding, e, levelAt, sumGrid, outlierGrid], Nat.zero_le _⟩
    rename_i y _
    have k : y ∈ spec.ofKind ["Scored"] := e ▸ .head _
    obtain ⟨D, rule, w⟩ := some_rule h k
    have one := (of_decide_eq_true h).2.1.2.2.2 y k
    obtain ⟨a, b, c⟩ := all D rule
    simp only [Decoding.lists, Decoding.levels, Decoding.hottest, one, w, Option.elim]
    exact ⟨decide_eq_true ⟨few, level_mem a, level_mem b, fun _ => rfl⟩, c⟩
  · obtain ⟨a, b⟩ := unscored l ((no_rule h).1 no)
    have few := (of_decide_eq_true l.1).1
    refine ⟨?_, b⟩
    have := Score.number_wire few
    exact Option.some.inj (this.symm.trans ((congrArg Score.number a).trans (by decide)))

end Proofs.Tie
