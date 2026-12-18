-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Code.CommitAndProve
import Statements.Notion
import KL.ArchPickedSet
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **A preprocessing argument in the implementation's form.** A preprocessing argument with a provider (`PreprocessingArgument.Provider`) is copied into the implementation's type, which holds both. The algorithms are copied node by node (`RandomizedAlgorithm.asOracleAlgorithm`).

There are two committed parts, the model and one block of constraints, in the provider's form. Each verifier key also holds both commit keys.
Each part is committed, opened and checked under its commit key.
The provider counts. It proves $N$ requests and declines the later ones. -/
def PreprocessingArgument.Provider.copy {R} {A : PreprocessingArgument R}
    (provider : A.Provider) (N : ℕ) :
    CommitAndProve.Architecture.Argument 256 A.KeyName (blocks := 1)
      (·.elim provider.Model fun _ => provider.Constraints) R.Request :=
  let copy {α} (step : DeterministicAlgorithm α) :=
    step.toRandomized.asOracleAlgorithm
  { A with
    CommitKey _ := A.CommitKey
    KeyName _ := A.CommitKey
    Coins := (·.elim A.model.Opening fun _ => A.constraints.Opening)
    VerifierKey := (A.CommitKey × A.CommitKey) × A.VerifierKey
    index := copy do
      pure ((← A.index).map fun (ck, keys) =>
        ((·.elim ck.1 fun _ => ck.2),
          fun key => ((keys key).1, ck, (keys key).2)))
    name _ := id
    named := fun (ck, _) part => part.elim ck.1 fun _ => ck.2
    State := provider.ModelState × Option (provider.State × ℕ)
    commitModel key w := RandomizedAlgorithm.asOracleAlgorithm do
      let ((C, π), first) ← provider.commitModel key w
      pure ((C, π, provider.modelOpening first), first, none)
    commitBlock := fun _ key (first, _) g =>
      RandomizedAlgorithm.asOracleAlgorithm do
        let ((C, π), state) ← provider.commitConstraints key first g
        pure ((C, π, provider.constraintsOpening state),
          first, some (state, N))
    opens
      | none, key, C, w, x =>
        copy (A.model.opens key C (provider.model w) x)
      | some _, key, C, g, x =>
        copy (A.constraints.opens key C (provider.constraints g) x)
    verifyCommit part key C π :=
      copy (part.elim A.model.verify (fun _ => A.constraints.verify) key C π)
    prove
      | key, (first, some (state, left + 1)), r =>
        RandomizedAlgorithm.asOracleAlgorithm do
          let (proof, state) ← provider.prove key state r
          pure (some proof, first, some (state, left))
      | _, state, _ => .pure (none, state)
    verify := fun (_, key) C r proof =>
      copy (A.verify key (C none) (C (some 0)) r proof) }

/-! **A simulator in the implementation's form.** The copy of a simulator (`StatefulSimulator`) runs the indexer itself, and counts as the provider does. -/
def StatefulSimulator.copy {R} {A : PreprocessingArgument R}
    (S : StatefulSimulator A.Keys A.Published (A.KeyName × R.Request) A.Proof)
    (provider : A.Provider) (N : ℕ) :
    CommitAndProve.Architecture.Setter (provider.copy N) Unit where
  State := S.State × ℕ
  start := do
    let some keys ← (provider.copy N).index | pure none
    let ((first, second), state) ← (S.start ((keys.1 none, keys.1 (some 0)),
      fun key => ((keys.2 key).1, (keys.2 key).2.2))).asOracleAlgorithm
    pure (some ((keys, (·.elim first fun _ => second)), state, N))
  set := fun (state, _) => S.programmed state
  prove
    | (state, left + 1), x, _ => RandomizedAlgorithm.asOracleAlgorithm do
      let (proof, state) ← S.simulateProof state x
      pure (some proof, state, left)
    | state, _, _ => .pure (none, state)

end Statements
