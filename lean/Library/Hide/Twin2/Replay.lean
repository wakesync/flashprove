-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Replay.lean: a deterministic program that is run again on a table which holds its own answers returns the same result and leaves
the table as it is. Generic: programs, tables of answers (Face/Simulator), no protocol. "Asked" says that a table holds every answer on the
program's path; it lasts while the table grows, and the result is the program's value at the table read as a hash function.
It says nothing of who else may have asked these inputs.
-/
import Face.Simulator
import Face.FixedString

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference

local notation "Alg" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm

variable {α β State : Type}

theorem bind_congr_support {p : PMF α} {f g : α → PMF β} (e : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext y
  simp only [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · rw [e x ((PMF.mem_support_iff _ _).2 hx)]

/-! ## 1. Tables -/

/-- The second table holds the answers of the first. -/
def Within (T U : Table) : Prop := ∀ x d, T x = some d → U x = some d

theorem Within.refl (T : Table) : Within T T := fun _ _ e => e
theorem Within.trans {T U V : Table} (a : Within T U) (b : Within U V) : Within T V := fun x d e => b x d (a x d e)

theorem within_program (T : Table) (point : BitString × Digest) : Within T (T.program point) := fun x d e => by
  simp only [Table.program, e, Option.some_or]

theorem within_programAll : ∀ (points : List (Bytes × Digest)) (T : Table), Within T (programAll T points)
  | [], T => Within.refl T
  | _ :: rest, T => (within_program T _).trans (within_programAll rest _)

theorem program_of_some {T : Table} {x : BitString} {d : Digest} (e : T x = some d) (fresh : Digest) : T.program (x, fresh) = T := by
  funext y
  by_cases c : y = x
  · subst c; simp only [Table.program, e, Option.some_or]
  · simp only [Table.program, c, if_false, Option.or_none]

/-- A question that the table holds is answered from it. -/
theorem answer_of_some {T : Table} {x : BitString} {d : Digest} (e : T x = some d) : T.answer x = PMF.pure (d, T) := by
  simp only [Table.answer, e, Option.getD_some, program_of_some e]
  exact PMF.map_const _ _

theorem answer_support {T : Table} {x : BitString} {r : Digest × Table} (mem : r ∈ (T.answer x).support) : Within T r.2 ∧ r.2 x = some r.1 := by
  obtain ⟨fresh, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
  refine ⟨within_program T _, ?_⟩
  cases e : T x with
  | none => simp only [Table.program, e, Option.none_or, if_true, Option.getD_none]
  | some d => simp only [Table.program, e, Option.some_or, Option.getD_some]

/-- The table as a hash function; where it holds nothing the value is of no account. -/
def asHash (T : Table) : Hash := fun x => (T x).getD default

/-! ## 2. Programs whose questions a table holds -/

/-- The table holds the answer to every question on the program's path. -/
def Asked (T : Table) : Alg α → Prop
  | .done _ => True
  | .query x next => ∃ d, T x = some d ∧ Asked T (next d)

theorem Asked.mono {T U : Table} (le : Within T U) : ∀ {p : Alg α}, Asked T p → Asked U p ∧ p.evaluate (asHash U) = p.evaluate (asHash T)
  | .done _, _ => ⟨trivial, rfl⟩
  | .query x next, ⟨d, e, rest⟩ => by
    have both := Asked.mono le rest
    refine ⟨⟨d, le x d e, both.1⟩, ?_⟩
    simp only [DeterministicOracleAlgorithm.evaluate, asHash, e, le x d e, Option.getD_some]
    exact both.2

/-- **Replay.** -/
theorem Asked.run {T : Table} : ∀ {p : Alg α}, Asked T p → p.asExperimentStep.answeredBy Table.answer T = PMF.pure (p.evaluate (asHash T), T)
  | .done _, _ => rfl
  | .query x next, ⟨d, e, rest⟩ => by
    show (T.answer x).bind _ = _
    rw [answer_of_some e, PMF.pure_bind]
    simp only [DeterministicOracleAlgorithm.evaluate, asHash, e, Option.getD_some]
    exact Asked.run rest

/-- After a run the table holds the program's answers, and the result is its value there. -/
theorem asked_after : ∀ (p : Alg α) (T : Table) (r : α × Table), r ∈ (p.asExperimentStep.answeredBy Table.answer T).support →
    Within T r.2 ∧ Asked r.2 p ∧ r.1 = p.evaluate (asHash r.2)
  | .done a, T, r, mem => by
    have e : r = (a, T) := (PMF.mem_support_pure_iff _ _).1 mem
    subst e
    exact ⟨Within.refl T, trivial, rfl⟩
  | .query x next, T, r, mem => by
    obtain ⟨s, hs, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    obtain ⟨le, at_x⟩ := answer_support hs
    obtain ⟨le', asked, value⟩ := asked_after (next s.1) s.2 r mem
    refine ⟨le.trans le', ⟨s.1, le' x _ at_x, asked⟩, ?_⟩
    simp only [DeterministicOracleAlgorithm.evaluate, asHash, le' x _ at_x, Option.getD_some]
    exact value

theorem asked_bind {T : Table} (f : α → Alg β) : ∀ p : Alg α, Asked T (p >>= f) ↔ Asked T p ∧ Asked T (f (p.evaluate (asHash T)))
  | .done _ => (true_and _).symm.to_iff
  | .query x next => by
    show (∃ d, T x = some d ∧ Asked T (next d >>= f)) ↔ (∃ d, T x = some d ∧ Asked T (next d)) ∧ _
    constructor
    · rintro ⟨d, e, rest⟩
      have both := (asked_bind f (next d)).1 rest
      refine ⟨⟨d, e, both.1⟩, ?_⟩
      simp only [DeterministicOracleAlgorithm.evaluate, asHash, e, Option.getD_some]
      exact both.2
    · rintro ⟨⟨d, e, rest⟩, last⟩
      simp only [DeterministicOracleAlgorithm.evaluate, asHash, e, Option.getD_some] at last
      exact ⟨d, e, (asked_bind f (next d)).2 ⟨rest, last⟩⟩

/-! ## 3. Runs in steps -/

theorem answeredBy_bind (answer : State → BitString → PMF (Digest × State)) (f : α → RA β) : ∀ (p : RA α) (s : State),
    (p >>= f).answeredBy answer s = (p.answeredBy answer s).bind fun r => (f r.1).answeredBy answer r.2
  | .done a, s => (PMF.pure_bind (a, s) fun r => (f r.1).answeredBy answer r.2).symm
  | .query x next, s => by
    show (answer s x).bind (fun r => ((next r.1) >>= f).answeredBy answer r.2) = ((answer s x).bind _).bind _
    rw [PMF.bind_bind]; congr 1; funext r; exact answeredBy_bind answer f (next r.1) r.2
  | .sample _ next, s => by
    show (PMF.uniformOfFintype _).bind (fun d => ((next d) >>= f).answeredBy answer s) = ((PMF.uniformOfFintype _).bind _).bind _
    rw [PMF.bind_bind]; congr 1; funext d; exact answeredBy_bind answer f (next d) s

theorem step_bind (f : α → Alg β) : ∀ p : Alg α, (p >>= f).asExperimentStep = p.asExperimentStep >>= fun a => (f a).asExperimentStep
  | .done _ => rfl
  | .query x next => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => step_bind f (next d))

/-- **A program that starts with an asked program** goes on from that program's value. -/
theorem Asked.skip {T : Table} {p : Alg α} (asked : Asked T p) (f : α → Alg β) :
    (p >>= f).asExperimentStep.answeredBy Table.answer T = (f (p.evaluate (asHash T))).asExperimentStep.answeredBy Table.answer T := by
  rw [step_bind, answeredBy_bind, asked.run, PMF.pure_bind]

/-! ## 4. Prescribed values -/

theorem lawful : LawfulMonad DeterministicOracleAlgorithm := LawfulMonad.mk' _
  (id_map := fun x => by
    show x.bind _ = x
    induction x with
    | done a => rfl
    | query i k ih => exact congrArg _ (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    show (x.bind f).bind g = x.bind _
    induction x with
    | done a => rfl
    | query i k ih => exact congrArg _ (funext ih))

theorem skip_pure (values : BitString → Option Digest) (a : α) : (pure a : Alg α).withValues values = pure a := rfl

theorem skip_bind (values : BitString → Option Digest) (f : α → Alg β) : ∀ p : Alg α,
    (p >>= f).withValues values = p.withValues values >>= fun a => (f a).withValues values
  | .done _ => rfl
  | .query x next => by
    show DeterministicOracleAlgorithm.withValues values (.query x fun d => next d >>= f) = _
    simp only [DeterministicOracleAlgorithm.withValues]
    cases values x with
    | some d => exact skip_bind values f (next d)
    | none => exact congrArg (DeterministicOracleAlgorithm.query x) (funext fun d => skip_bind values f (next d))

/-- A program whose questions the table holds, with the table's values prescribed, asks nothing. -/
theorem Asked.withValues {T : Table} : ∀ {p : Alg α}, Asked T p → p.withValues T = pure (p.evaluate (asHash T))
  | .done _, _ => rfl
  | .query x next, ⟨d, e, rest⟩ => by
    simp only [DeterministicOracleAlgorithm.withValues, DeterministicOracleAlgorithm.evaluate, asHash, e, Option.getD_some]
    exact Asked.withValues rest

/-- And conversely. -/
theorem asked_of_pure {T : Table} {a : α} : ∀ {p : Alg α}, p.withValues T = pure a → Asked T p ∧ p.evaluate (asHash T) = a
  | .done _, e => ⟨trivial, by cases e; rfl⟩
  | .query x next, e => by
    simp only [DeterministicOracleAlgorithm.withValues] at e
    cases h : T x with
    | some d =>
      rw [h] at e
      have both := asked_of_pure (p := next d) e
      refine ⟨⟨d, h, both.1⟩, ?_⟩
      simp only [DeterministicOracleAlgorithm.evaluate, asHash, h, Option.getD_some]
      exact both.2
    | none =>
      rw [h] at e
      cases e

/-- **On a table, a program runs as the program that skips what a part of the table holds.** -/
theorem run_skipping : ∀ (p : Alg α) {V T : Table}, Within V T →
    (p.withValues V).asExperimentStep.answeredBy Table.answer T = p.asExperimentStep.answeredBy Table.answer T
  | .done _, _, _, _ => rfl
  | .query x next, V, T, le => by
    simp only [DeterministicOracleAlgorithm.withValues]
    cases e : V x with
    | some d =>
      show _ = (T.answer x).bind _
      rw [answer_of_some (le x d e), PMF.pure_bind]
      exact run_skipping (next d) le
    | none =>
      show (T.answer x).bind _ = (T.answer x).bind _
      refine bind_congr_support fun r mem => ?_
      exact run_skipping (next r.1) (le.trans (answer_support mem).1)

end FlashProve.Compiler.Twin2
