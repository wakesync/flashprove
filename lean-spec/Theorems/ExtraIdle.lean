-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PartialCounting
import Statements.Running
import Statements.ShowingLater
import Proofs.Extra.Idle
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Delayed disclosure needs no hash queries and has an activity bound, also after mixing.** Let $t \in \mathbb{N}$, and let the idle instances be the disclosure instructions, which disclose a request or a disclosable item. Each of the following provers has the activity bound $t$ (`StatefulProver.WorksAtMost`):

- a bound-enforcing batch prover for $t$ proving steps (`KeyedIOP.boundEnforcingProver`);
- a bound-enforcing batch prover for extended parameters and $t$ proving steps (`ExtendedParameters.boundEnforcingProver`);
- a prover with delayed disclosure for $t$ proving steps (`StatefulProver.disclosingLater`).
If provers $Z_0, \dots, Z_m$ have the activity bound $t$ for one set of idle instances, then so has their mixed prover (`StatefulProver.mixed`). -/
theorem disclosingNeedsNoQueries (t : ℕ) :
    (∀ D (I : KeyedIOP D) IsValid H bound secrets,
      (I.boundEnforcingProver IsValid H bound secrets t).WorksAtMost
        (.range .inr) t) ∧
    (∀ K (T : Translator K) check (pp : ExtendedParameters T check)
        H secrets Provable,
      (pp.boundEnforcingProver H secrets Provable t).WorksAtMost (.range .inr)
          t) ∧
    (∀ {Keys Published X Proof Common Item Common' Own : Type}
      (Z : StatefulProver Keys Published X Proof)
      (read : X → Divided Common Item) (split : Proof → Divided Common' Own),
      (Z.disclosingLater read split t).WorksAtMost (.range .inr) t) ∧
    ∀ {Keys Published X Proof : Type} {m : ℕ}
      (Z : Fin (m + 1) → StatefulProver Keys Published X Proof) idle,
      (∀ i, (Z i).WorksAtMost idle t) →
        (StatefulProver.mixed Z).WorksAtMost idle t := by
  with_reducible_and_instances exact @Proved.disclosingNeedsNoQueries t

end Statements
