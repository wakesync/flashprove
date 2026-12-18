-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Swap.lean: on a table of answers that is filled as it is asked, the order of two programs doesn't matter, and a program that was just run
may be run again. So questions at public inputs that stand in the middle of a file's program can be asked first. Generic.
-/
import Hide.Twin2.Replay

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference

local notation "Alg" => DeterministicOracleAlgorithm

variable {α β γ : Type}

/-- A program on a table. -/
abbrev onTable (p : Alg α) (T : Table) : PMF (α × Table) := p.asExperimentStep.answeredBy Table.answer T

theorem onTable_bind (p : Alg α) (f : α → Alg β) (T : Table) : onTable (p >>= f) T = (onTable p T).bind fun r => onTable (f r.1) r.2 := by
  rw [onTable, step_bind, answeredBy_bind]

theorem onTable_pure (a : α) (T : Table) : onTable (pure a : Alg α) T = PMF.pure (a, T) := rfl

theorem onTable_query (x : BitString) (next : Digest → Alg α) (T : Table) :
    onTable (.query x next) T = (T.answer x).bind fun r => onTable (next r.1) r.2 := rfl

theorem program_apply_ne (T : Table) {x y : BitString} (ne : y ≠ x) (a : Digest) : T.program (x, a) y = T y := by
  simp only [Table.program, ne, if_false, Option.or_none]

theorem program_apply_self (T : Table) (x : BitString) (a : Digest) : T.program (x, a) x = some ((T x).getD a) := by
  cases e : T x <;> simp [Table.program, e]

theorem program_comm (T : Table) {x y : BitString} (ne : y ≠ x) (a b : Digest) : (T.program (x, a)).program (y, b) = (T.program (y, b)).program (x, a) := by
  funext z
  by_cases zx : z = x
  · subst zx
    simp only [Table.program, if_true, Ne.symm ne, if_false, Option.or_none]
  · simp only [Table.program, zx, if_false, Option.or_none]

/-- **Two questions in either order.** -/
theorem answer_comm (T : Table) (x y : BitString) (F : Digest → Digest → Table → PMF γ) :
    ((T.answer x).bind fun r => (r.2.answer y).bind fun s => F r.1 s.1 s.2) = (T.answer y).bind fun s => (s.2.answer x).bind fun r => F r.1 s.1 r.2 := by
  simp only [Table.answer, PMF.bind_map, Function.comp_def]
  by_cases ne : y = x
  · subst ne
    simp only [program_apply_self, Option.getD_some, program_of_some (program_apply_self T y _), PMF.bind_const]
  · rw [PMF.bind_comm]
    simp only [program_apply_ne T ne, program_apply_ne T (Ne.symm ne), program_comm T ne]

/-- A question behind a program is the question before it. -/
theorem query_swap (x : BitString) : ∀ (b : Alg β) (f : Digest → β → Alg γ) (T : Table),
    onTable (.query x fun d => b >>= fun y => f d y) T = onTable (b >>= fun y => .query x fun d => f d y) T
  | .done _, _, _ => rfl
  | .query z next, f, T => by
    show onTable (.query x fun d => .query z fun e => next e >>= fun y => f d y) T = onTable (.query z fun e => next e >>= fun y => .query x fun d => f d y) T
    simp only [onTable_query]
    rw [answer_comm T x z fun d e U => onTable (next e >>= fun y => f d y) U]
    refine congrArg _ (funext fun s => ?_)
    exact query_swap x (next s.1) f s.2

/-- **Two programs in either order.** -/
theorem swap : ∀ (a : Alg α) (b : Alg β) (f : α → β → Alg γ) (T : Table),
    onTable (a >>= fun x => b >>= fun y => f x y) T = onTable (b >>= fun y => a >>= fun x => f x y) T
  | .done _, _, _, _ => rfl
  | .query z next, b, f, T => by
    have step : onTable (.query z fun d => next d >>= fun x => b >>= fun y => f x y) T = onTable (.query z fun d => b >>= fun y => next d >>= fun x => f x y) T := by
      simp only [onTable_query]
      exact congrArg _ (funext fun r => swap (next r.1) b f r.2)
    exact step.trans (query_swap z b (fun d y => next d >>= fun x => f x y) T)

/-- **A program run twice in a row** is run once. -/
theorem twice (p : Alg α) (f : α → α → Alg β) (T : Table) : onTable (p >>= fun x => p >>= fun y => f x y) T = onTable (p >>= fun x => f x x) T := by
  rw [onTable_bind, onTable_bind]
  refine bind_congr_support fun r mem => ?_
  obtain ⟨-, asked, value⟩ := asked_after p T r mem
  rw [onTable, asked.skip, ← value]

/-! ## Asked early -/

/-- Running q before p changes nothing: p runs q anyway. -/
def Absorbs (q : Alg α) (p : Alg β) : Prop := ∀ T, onTable (q >>= fun _ => p) T = onTable p T

theorem Absorbs.here (q : Alg α) (f : α → Alg β) : Absorbs q (q >>= f) := fun T => twice q (fun _ y => f y) T

theorem Absorbs.bind {q : Alg α} (a : Alg β) {g : β → Alg γ} (each : ∀ x, Absorbs q (g x)) : Absorbs q (a >>= g) := fun T => by
  rw [swap q a (fun _ x => g x) T, onTable_bind, onTable_bind]
  exact congrArg _ (funext fun r => each r.1 r.2)

theorem Absorbs.first {q : Alg α} {a : Alg β} (one : Absorbs q a) (g : β → Alg γ) : Absorbs q (a >>= g) := fun T => by
  haveI := lawful
  rw [← bind_assoc, onTable_bind, one T, ← onTable_bind]

theorem Absorbs.seq {q : Alg α} {q' : α → Alg β} {p : Alg γ} (one : Absorbs q p) (two : ∀ x, Absorbs (q' x) p) : Absorbs (q >>= q') p := fun T => by
  haveI := lawful
  rw [bind_assoc, onTable_bind]
  have each : (fun r : α × Table => onTable (q' r.1 >>= fun _ => p) r.2) = fun r => onTable p r.2 := funext fun r => two r.1 r.2
  rw [each]
  exact (onTable_bind q (fun _ => p) T).symm.trans (one T)

theorem Absorbs.pure (a : α) (p : Alg β) : Absorbs (pure a : Alg α) p := fun _ => rfl

end FlashProve.Compiler.Twin2
