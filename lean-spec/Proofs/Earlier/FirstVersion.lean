-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import AsPublished.Cut
import AsPublished.MoreStatements
import Proofs.Earlier.Argument
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **An argument system in the first version's terms.** The implementation holds a copy of the first version's definitions, with names that begin with FlashProve0160. The _copy_ of an argument system (`ArgumentSystem`) is the system of that type with the same sets and model, and with the same trees for its algorithms (`RandomizedAlgorithm`, `DeterministicAlgorithm`). -/
def ArgumentSystem.copy (system : ArgumentSystem) :
    FlashProve0160.ArgumentSystem :=
  let randomized {α : Type} (a : RandomizedAlgorithm α) :
      FlashProve0160.RandomizedAlgorithm α :=
    a.rec .done (fun x _ => .query x) fun n _ => .sample n
  let deterministic {α : Type} (a : DeterministicAlgorithm α) :
      FlashProve0160.DeterministicAlgorithm α :=
    a.rec .done fun x _ => .query x
  { system with
    sampleCommitmentRandomness :=
      randomized system.sampleCommitmentRandomness
    commit w r := deterministic (system.commit w r)
    prove w r x y := randomized (system.prove w r x y)
    verify C x y π := deterministic (system.verify C x y π) }

end Statements
