-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Program.lean: what prescribed values (withValues) and programmed points (programAll) do to a table of answers, layer letters.
- withValues goes through bind and steps, and is nothing on programs that ask no such input.
- programAll adds entries, the older answer winning (programAll_eq, add_apply); tables laid layer each other (layer): a question, and points, off the
  lower table go through (answer_layer, add_layer).
No probability is bounded here.
-/
import Hide.Twin2.Base

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference RandomizedOracleAlgorithm

variable {α β : Type}

/-! ## 1. Prescribed values -/

section values
variable (v : BitString → Option Digest)

theorem withValues_bind (f : α → RandomizedOracleAlgorithm β) : ∀ a : RandomizedOracleAlgorithm α,
    (a.bind f).withValues v = (a.withValues v).bind fun x => (f x).withValues v
  | .done _ => rfl
  | .query x k => by
    simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.withValues]
    cases v x with
    | none => simp only [RandomizedOracleAlgorithm.bind, withValues_bind f]
    | some d => exact withValues_bind f (k d)
  | .sample b k => by simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.withValues, withValues_bind f]

theorem withValues_step : ∀ a : DeterministicOracleAlgorithm α, a.asExperimentStep.withValues v = (a.withValues v).asExperimentStep
  | .done _ => rfl
  | .query x k => by
    simp only [DeterministicOracleAlgorithm.asExperimentStep, RandomizedOracleAlgorithm.withValues, DeterministicOracleAlgorithm.withValues]
    cases v x with
    | none => simp only [DeterministicOracleAlgorithm.asExperimentStep, withValues_step]
    | some d => exact withValues_step (k d)

/-- Nothing changes in a program that asks no input with a value. -/
theorem withValues_of_asksOnly : ∀ a : RandomizedOracleAlgorithm α, a.AsksOnly (fun x => v x = none) → a.withValues v = a
  | .done _, _ => rfl
  | .query x k, h => by
    simp only [RandomizedOracleAlgorithm.withValues, h.1]
    exact congrArg _ (funext fun d => withValues_of_asksOnly (k d) (h.2 d))
  | .sample b k, h => by
    simp only [RandomizedOracleAlgorithm.withValues]
    exact congrArg _ (funext fun d => withValues_of_asksOnly (k d) (h d))

theorem asksOnly_of_quiet (P : BitString → Prop) : ∀ a : RandomizedOracleAlgorithm α, a.QueryBound 0 → a.AsksOnly P
  | .done _, _ => trivial
  | .query _ _, h => h.elim
  | .sample _ k, h => fun d => asksOnly_of_quiet P (k d) (h d)

theorem withValues_of_quiet (a : RandomizedOracleAlgorithm α) (h : a.QueryBound 0) : a.withValues v = a :=
  withValues_of_asksOnly v a (asksOnly_of_quiet _ a h)

end values

/-- A program without queries layer a table: its law, and the table as it was. -/
theorem answeredBy_quiet {σ : Type} (answer : σ → BitString → PMF (Digest × σ)) (hash : Hash) : ∀ (a : RandomizedOracleAlgorithm α) (s : σ),
    a.QueryBound 0 → a.answeredBy answer s = (a.run hash).map fun x => (x, s)
  | .done a, s, _ => (PMF.pure_map (fun x => (x, s)) a).symm
  | .query _ _, _, h => h.elim
  | .sample b k, s, h => by
    rw [answeredBy_sample]
    simp only [RandomizedOracleAlgorithm.run]
    rw [PMF.map_bind]
    exact congrArg _ (funext fun d => answeredBy_quiet answer hash (k d) s (h d))

/-! ## 2. Entries and tables -/

/-- Inputs with their answers. -/
abbrev Entries : Type := List (BitString × Digest)

/-- The bits of bytes, as the compiler's one call of the hash function spells them. -/
def bits (bytes : Bytes) : BitString := bytes.flatMap fun byte => (List.range 8).map byte.toNat.testBit

/-- A list of entries as a table; the first entry of an input counts. -/
def tableOf (entries : Entries) : Table := fun x => entries.lookup x

/-- The upper table, and the lower one where the upper has no answer. -/
def layer (upper lower : Table) : Table := fun x => (upper x).or (lower x)

/-- The table with more entries; what it holds stays. -/
def add (t : Table) (entries : Entries) : Table := entries.foldl Table.program t

theorem add_eq_layer : ∀ (entries : Entries) (t : Table), add t entries = layer t (tableOf entries)
  | [], t => by funext x; simp [add, layer, tableOf]
  | (y, d) :: rest, t => by
    show add (t.program (y, d)) rest = _
    rw [add_eq_layer rest]
    funext x
    simp only [layer, tableOf, Table.program, List.lookup_cons]
    by_cases h : x = y
    · subst h; cases t x <;> simp
    · have h' : (x == y) = false := by simpa using h
      simp [h, h']

theorem mem_of_lookup : ∀ (entries : Entries) (x : BitString) (d : Digest), entries.lookup x = some d → (x, d) ∈ entries
  | [], _, _, h => by simp at h
  | (y, c) :: rest, x, d, h => by
    rw [List.lookup_cons] at h
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have e' : (x == y) = false := by simpa using e
      rw [e'] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup rest x d h)

theorem add_apply (t : Table) (entries : Entries) (x : BitString) : add t entries x = (t x).or (entries.lookup x) := by
  rw [add_eq_layer]; rfl

theorem programAll_eq (t : Table) (points : List (Bytes × Digest)) : programAll t points = add t (points.map fun point => (bits point.1, point.2)) := by
  unfold programAll add
  rw [List.foldl_map]
  rfl

theorem add_append (t : Table) (a b : Entries) : add t (a ++ b) = add (add t a) b := List.foldl_append ..

theorem layer_assoc (a b c : Table) : layer (layer a b) c = layer a (layer b c) := by
  funext x; simp only [layer]; cases a x <;> simp

/-- Two tables that share no input may change places. -/
theorem layer_comm {a b : Table} (apart : ∀ x, a x = none ∨ b x = none) : layer a b = layer b a := by
  funext x
  simp only [layer]
  rcases apart x with h | h <;> rw [h] <;> cases (a x) <;> cases (b x) <;> simp

/-- **Points off the lower table** are added to the upper one. -/
theorem add_layer (upper lower : Table) (entries : Entries) (off : ∀ e ∈ entries, lower e.1 = none) :
    add (layer upper lower) entries = layer (add upper entries) lower := by
  rw [add_eq_layer, add_eq_layer, layer_assoc, layer_assoc]
  congr 1
  refine layer_comm fun x => ?_
  cases h : tableOf entries x with
  | none => exact .inr rfl
  | some d =>
    refine .inl ?_
    have m : (x, d) ∈ entries := mem_of_lookup _ _ _ h
    exact off _ m

theorem program_layer (upper lower : Table) (e : BitString × Digest) (off : lower e.1 = none) :
    (layer upper lower).program e = layer (upper.program e) lower :=
  add_layer upper lower [e] fun e' h => by rw [List.mem_singleton.mp h]; exact off

/-- **A question off the lower table** is answered by the upper one. -/
theorem answer_layer (upper lower : Table) (x : BitString) (off : lower x = none) :
    (layer upper lower).answer x = (upper.answer x).map fun r => (r.1, layer r.2 lower) := by
  unfold Table.answer
  rw [PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun fresh => ?_)
  show (((upper x).or (lower x)).getD fresh, _) = ((upper x).getD fresh, _)
  rw [off, program_layer upper lower (x, fresh) off]
  simp

end FlashProve.Compiler.Twin2
