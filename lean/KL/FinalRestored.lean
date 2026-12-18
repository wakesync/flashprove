-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRestored.lean: a service that is put back to earlier states, as after a restored backup. -/
import KL.FinalKeys
import KL.RolledBack
noncomputable section
namespace KL.Final
open FlashProve FlashProve.Compiler VerifiableInference
variable {I : Interface}
/-- Before a batch the service may be put back to a state in which an earlier batch began; the number of batches so far and the batch itself pick which. -/
def restored (service : Service I) (back : ℕ → I.Mode → List ClientRequest → Option ℕ) : Service I where
  State := service.State × List service.State
  start := service.start.bind fun started => .done (started.1, started.2.1, started.2.2, [])
  batch state mode requests := let now := ((back state.2.length mode requests).bind (state.2[·]?)).getD state.1
    (service.batch now mode requests).bind fun made => .done (made.1, made.2.1, made.2.2, state.2 ++ [now])
  part state batch ask := (service.part state.1 batch ask).bind fun made => .done (made.1, made.2, state.2)
theorem Proof.noParts {n} : ∀ {A : Adversary I} {q seen}, A.Bounded q 0 seen → A.Bounded q n seen
  | .stop, _, _, _ => trivial | .query .., _, _, b => ⟨b.1, fun d => noParts (b.2 d)⟩ | .sample .., _, _, b | .nextBatch .., _, _, b => fun d => noParts (b d) | .askPart .., _, _, b => absurd b.1 (lt_irrefl _)
theorem Proof.restored_asks {S : Service I} {a b c back} (k : S.AsksAtMost a b c) : (restored S back).AsksAtMost a b c := by
  obtain ⟨R, x, y, z⟩ := k
  refine ⟨fun s => R s.1 ∧ ∀ t ∈ s.2, R t, Rolled.few x, Rolled.all _ y fun _ r => ⟨r, nofun⟩, fun s r => ⟨fun m q => ?_, fun i a => ⟨Rolled.few ((z _ r.1).2 ..).1, Rolled.all _ ((z _ r.1).2 ..).2 fun _ u => ⟨u, r.2⟩⟩⟩⟩
  have now : R (((back s.2.length m q).bind (s.2[·]?)).getD s.1) := by
    cases e : (back s.2.length m q).bind (s.2[·]?); · exact r.1
    obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact r.2 _ (List.mem_of_getElem? e)
  exact ⟨Rolled.few ((z _ now).1 m q).1, Rolled.all _ ((z _ now).1 m q).2 fun _ u => ⟨u, List.forall_mem_append.2 ⟨r.2, List.forall_mem_singleton.2 now⟩⟩⟩
end KL.Final
