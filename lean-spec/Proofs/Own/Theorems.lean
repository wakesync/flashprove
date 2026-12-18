-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Bar
import Proofs.Blind.ServiceTheorems
import Proofs.Formats.Guess
import Proofs.Goals.RenewalTheorems
import Proofs.Goals.Theorems

open scoped Proofs.Conditions

/-! The page's theorems on one service, for tables that are witnesses for its secrets. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal
open Statements Proofs Proofs.Prover Proofs.Blind Proofs.Own

namespace Proofs.Own

theorem sharp {files : ParsedVerifierDescription} {s₀} (first : ProverSetup files {s₀}) : ∃ S, ∀ s (plans : ProverSetup files {s}), plans.description = first.description →
    ZeroKnowledgeBy S ((plans.provers.service s).withBits files.iop.TakesIn) (leakBySlot files.iop.TakesIn (plans.provers.leakWithBits s)) first.provers.limits
      (files.zeroKnowledgeError + 1 / 2 ^ 151) := by
  obtain ⟨S, k⟩ := Services.onOneCopy files first.description
  refine ⟨S.perAsk.toServiceSimulator, fun s plans e => ?_⟩
  rw [show first.provers.limits = plans.provers.limits from congrArg (fun X => (plans.tables.provers X plans.alone plans.scoresToTry).limits) e.symm]
  exact (k s plans e).2.atOnce

theorem alike {I : Interface} {A B : Type} {S : ServiceSimulator I A B} {Z Z' : Service I} {leak leak' limits ε} {a a' : Batch I.Mode → A} {b b' : Batch I.Mode → B}
    (z : ZeroKnowledgeBy S Z leak limits ε) (z' : ZeroKnowledgeBy S Z' leak' limits ε) (e : ∀ x, leak x = PMF.pure (a x, b x)) (e' : ∀ x, leak' x = PMF.pure (a' x, b' x)) :
    LookAlike Z Z' (fun x => (leak x).map (·.1)) (fun x => (leak' x).map (·.1)) { limits with asks := 0 } (2 * ε) ∧ LookAlike Z Z' leak leak' limits (2 * ε) := by
  obtain rfl := funext e; obtain rfl := funext e'
  rw [two_mul]
  have k := Wrapper.lookAlike (zeroKnowledge_forClients z) (zeroKnowledge_forClients z')
  refine ⟨?_, Wrapper.lookAlike z z'⟩
  rw [LookAlike_eq_old] at k ⊢
  refine fun run run' u v w => k run run' u v fun view => ?_
  simpa only [Option.map_map, Function.comp_def, PMF.pure_map] using congrArg (Option.map fun t => (t.1, t.2.1, t.2.2.map (·, ()))) (w view)

theorem renewingLeak_eq {P : HolographicProtocol} (H : HonestProvers P) (s) : ∃ b : _ → List ℕ, ∀ x,
    H.renewingLeak s x = PMF.pure (x.mode.elim [] fun _ => H.told s.1 x, b x) :=
  ⟨fun x => x.mode.elim [] fun p => (List.range (P.maxBatchSize p)).map (P.bitsAt p s.1 s.2 (H.scored s.1 (x.members.map (·.1)))), by rintro ⟨_ | _, _⟩ <;> rfl⟩

theorem unasked {P : HolographicProtocol} {H : HonestProvers P} {s S limits ε} {Z : Service P.interface.withBits} (z : ZeroKnowledgeBy S Z (leakBySlot P.TakesIn (H.leakWithBits s)) limits ε) :
    ZeroKnowledgeBy (forClients S) Z (fun b => PMF.pure (Formats.toldNow H s b, ())) { limits with asks := 0 } ε := by
  have e b : ∃ c, leakBySlot P.TakesIn (H.leakWithBits s) b = PMF.pure (Formats.toldNow H s b, c) := ⟨_, (PMF.pure_map ..).trans rfl⟩
  choose c e using e
  rw [funext e] at z; exact zeroKnowledge_forClients z

end Proofs.Own

