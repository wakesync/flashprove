-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/SimulatorUncached_0.lean: tables that grow, and simulators that never change an answer. Reads Face/Simulator alone.
-/
import FaceProof.SimulatorMap

set_option autoImplicit false
noncomputable section

namespace VerifiableInference
variable {I J : Interface} {Now Later σ α : Type}

/-- What was known stays known. -/
def Table.Within (a b : Table) : Prop := ∀ x d, a x = some d → b x = some d

theorem Table.Within.refl (a : Table) : a.Within a := fun _ _ h => h
theorem Table.Within.trans {a b c : Table} (h : a.Within b) (h' : b.Within c) : a.Within c := fun x d e => h' x d (h x d e)

/-- The simulator never changes an answer. -/
structure Consistent (X : ServiceSimulator I Now Later) where
  known : X.State → Table
  again : ∀ s x d, known s x = some d → X.query s x = PMF.pure (d, s)
  learns : ∀ s x, ∀ r ∈ (X.query s x).support, known r.2 x = some r.1
  query : ∀ s x, ∀ r ∈ (X.query s x).support, (known s).Within (known r.2)
  batch : ∀ s mode requests now, ∀ r ∈ (X.batch s mode requests now).support, (known s).Within (known r.2.2)
  part : ∀ s i ask later, ∀ r ∈ (X.part s i ask later).support, (known s).Within (known r.2)

theorem answeredBy_within (answer : σ → BitString → PMF (Digest × σ)) (known : σ → Table)
    (h : ∀ s x, ∀ r ∈ (answer s x).support, (known s).Within (known r.2)) :
    ∀ (a : RandomizedOracleAlgorithm α) (s : σ), ∀ r ∈ (a.answeredBy answer s).support, (known s).Within (known r.2)
  | .done a, s, r, hr => by
    rw [answeredBy_done, PMF.mem_support_pure_iff] at hr
    subst hr; exact .refl _
  | .query x k, s, r, hr => by
    rw [answeredBy_query, PMF.mem_support_bind_iff] at hr
    obtain ⟨z, hz, hr⟩ := hr
    exact (h s x z hz).trans (answeredBy_within answer known h _ _ r hr)
  | .sample b k, s, r, hr => by
    rw [answeredBy_sample, PMF.mem_support_bind_iff] at hr
    obtain ⟨z, _, hr⟩ := hr
    exact answeredBy_within answer known h _ _ r hr

theorem Table.within_program (t : Table) (p : BitString × Digest) : t.Within (t.program p) := fun x d h => by
  simp [Table.program, h]

theorem Table.program_known (t : Table) {x : BitString} {d : Digest} (h : t x = some d) (d' : Digest) : t.program (x, d') = t := by
  funext y
  by_cases e : y = x
  · subst e; simp [Table.program, h]
  · simp [Table.program, e]

theorem Table.answer_within (t : Table) (x : BitString) : ∀ r ∈ (t.answer x).support, t.Within r.2 := fun r hr => by
  obtain ⟨d, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact t.within_program _

theorem Table.answer_learns (t : Table) (x : BitString) : ∀ r ∈ (t.answer x).support, r.2 x = some r.1 := fun r hr => by
  obtain ⟨d, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  cases h : t x <;> simp [Table.program, h]

end VerifiableInference

namespace FlashProve
open VerifiableInference FlashProve.Compiler

theorem within_programAll : ∀ (points : List (Compiler.Bytes × Digest)) (t : VerifiableInference.Table), t.Within (programAll t points)
  | [], t => .refl t
  | _ :: points, t => (t.within_program _).trans (within_programAll points _)

end FlashProve
