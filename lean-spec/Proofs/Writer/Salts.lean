-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Writer.Defs

/-! The page's `drawSalts` against the implementation's `withSalts`, whose table may have fewer trees. -/

noncomputable section
namespace Proofs.Writer
open Statements Proofs.Prover
open VerifiableInference (RandomizedOracleAlgorithm)
open FlashProve.Compiler (withSalts zeroSalts)
variable {α β : Type}

/-- The implementation's salts agree with the page's wherever its table has room. -/
def Near (trees : ℕ) (salts salts' : Salts) : Prop := ∀ index, Room trees index.2.1 → salts' index = salts index

theorem Near.refl (trees) (salts : Salts) : Near trees salts salts := fun _ _ => rfl

/-- The law of a table with random salts at these indices. -/
def table (first : ℕ) : List (ℕ × ℕ × ℕ) → PMF Salts
  | [] => PMF.pure (zeroSalts first)
  | index :: rest => (table first rest).bind fun s =>
    (PMF.uniformOfFintype (Fin (256 ^ (if index.1 = 0 then first else 32) - 1 + 1))).bind fun value =>
      PMF.pure (Function.update s index (littleEndian (if index.1 = 0 then first else 32) value))

@[irreducible] def indices (trees leaves : ℕ) : List (ℕ × ℕ × ℕ) := (List.range 8).product ((List.range trees).product (List.range leaves))

theorem run_drawSalts (first) (h : Hash) : (drawSalts first).run h = table first (indices (2 ^ 26) (2 ^ 35)) := by
  have (a b : ℕ) : RandomizedAlgorithm.run h (((List.range 8).product ((List.range a).product (List.range b))).foldrM
      (fun index (table : Salts) => RandomizedAlgorithm.sample (256 ^ (if index.1 = 0 then first else 32) - 1) fun value =>
        .done (Function.update table index (littleEndian (if index.1 = 0 then first else 32) value)))
      fun index => littleEndian (if index.1 = 0 then first else 32) 0) = table first (indices a b) := by
    rw [indices]
    generalize (List.range 8).product _ = l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldrM_cons, RandomizedAlgorithm.run_bind, ih]; rfl
  rw [drawSalts]
  exact this _ _

theorem run_withSalts (program : RandomizedOracleAlgorithm α) (trees leaves first) (h : Hash) :
    (withSalts program trees leaves first).run h = (program.run h).bind fun a => (table first (indices trees leaves)).map (a, ·) := by
  simp only [withSalts, Src.run_bind, Src.run_pure, indices]
  refine congrArg _ (funext fun a => congrArg (PMF.bind · _) ?_)
  change RandomizedOracleAlgorithm.run h (List.foldrM _ _ ((List.range 8).product ((List.range trees).product (List.range leaves)))) = _
  generalize (List.range 8).product _ = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldrM_cons, Src.run_bind, ih]; rfl

theorem table_full {first} : ∀ {l} {s : Salts}, s ∈ (table first l).support → FlashProve.Compiler.Salts.Full s first
  | [], _, m => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact fun _ => rfl
  | i :: l, _, m => by
    simp only [table, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at m
    obtain ⟨s, m, v, -, rfl⟩ := m
    intro j
    by_cases e : j = i
    · subst e; simp [zeroSalts, littleEndian, FlashProve.Compiler.littleEndian]
    · rw [Function.update_of_ne e]; exact table_full m j

theorem drawSalts_full {first} {h : Hash} {s} (m : s ∈ ((drawSalts first).run h).support) : FlashProve.Compiler.Salts.Full s first :=
  table_full (run_drawSalts first h ▸ m)

theorem full_salted {tape : RandomizedAlgorithm α} {n h a} (m : a ∈ (salted tape n h).support) : FlashProve.Compiler.Salts.Full a.2 n := by
  have full := fun s => drawSalts_full (first := n) (h := h) (s := s)
  rw [salted] at m
  generalize (drawSalts n).run h = d at m full
  obtain ⟨_, -, k⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨s, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 k
  exact full s drawn

theorem table_filter (first) (p : ℕ × ℕ × ℕ → Bool) (l) :
    table first (l.filter p) = (table first l).map fun s i => if p i then s i else zeroSalts first i := by
  induction l with
  | nil => simp [table, PMF.pure_map]
  | cons i l ih =>
    by_cases c : p i
    · simp only [List.filter_cons_of_pos c, table, ih, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
      refine congrArg _ (funext fun s => congrArg _ (funext fun v => congrArg _ (funext fun j => ?_)))
      by_cases e : j = i
      · subst e; simp [c]
      · simp [e]
    · simp only [List.filter_cons_of_neg c, table, ih, PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun s => (PMF.bind_const _ _).symm.trans (congrArg _ (funext fun v => congrArg PMF.pure (funext fun j => ?_))))
      by_cases e : j = i
      · subst e; simp [c]
      · simp [e]

theorem indices_filter {trees most} (le : trees ≤ most) (leaves) :
    (indices most leaves).filter (·.2.1 < trees) = indices trees leaves := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [indices, List.product, List.filter_flatMap, List.filter_map, Function.comp_def, List.range_add, List.flatMap_append,
    List.filter_append]
  refine List.flatMap_congr fun a _ => congrArg _ ?_
  rw [List.flatMap_eq_nil_iff (l := List.map _ _) |>.2, List.append_nil]
  · exact List.flatMap_congr fun b m => by simp [List.mem_range.1 m]
  · simp

theorem table_near {trees} (most : trees ≤ 2 ^ 26) (first) :
    Coupled (Near trees) (table first (indices (2 ^ 26) (2 ^ 35))) (table first (indices trees (2 ^ 35))) := by
  by_cases e : trees = 2 ^ 26
  · rw [e]; exact .refl fun _ _ => .refl _ _
  · rw [← indices_filter most]
    exact .of_map_right _ (table_filter ..) fun s _ i r => if_pos (decide_eq_true (r.resolve_right e))

/-- Coupled tapes stay coupled when each side adds its salts. -/
theorem salted_near {R : α → β → Prop} {tape : RandomizedAlgorithm α} {tape' : RandomizedOracleAlgorithm β} {h h' : Hash}
    (c : Coupled R (tape.run h) (tape'.run h')) {trees} (most : trees ≤ 2 ^ 26) (first) :
    Coupled (fun a b => R a.1 b.1 ∧ Near trees a.2 b.2 ∧ FlashProve.Compiler.Salts.Full b.2 first)
      (salted tape first h) ((withSalts tape' trees (2 ^ 35) first).run h') := by
  rw [salted, run_drawSalts, run_withSalts]
  exact c.bind fun a _ b _ r => (table_near most first).map fun _ _ _ m n => ⟨r, n, table_full m⟩

end Proofs.Writer
