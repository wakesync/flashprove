-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
import Statements.Oracle
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Malicious verifiers.** A _malicious verifier_ is a tree of moves. It stops, queries the hash function, samples a number, or requests the next proof, which comes with its _instance_. Unless it stops, it goes on with what it is given. -/
inductive InstanceVerifier (Instance Proof : Type) : Type
  | stop
  | query (input : BitString)
      (next : Digest → InstanceVerifier Instance Proof)
  | sample (bound : ℕ)
      (next : Fin (bound + 1) → InstanceVerifier Instance Proof)
  | requestProof (next : Instance → Proof → InstanceVerifier Instance Proof)

/-! **Query bounds of a malicious verifier.** It _makes at most_ $n$ queries if no path of its tree has more. -/
def InstanceVerifier.QueryBound {Instance Proof : Type} :
    InstanceVerifier Instance Proof → ℕ → Prop
  | .stop, _ => True
  | .query _ next, t => 0 < t ∧ ∀ a, (next a).QueryBound (t - 1)
  | .sample _ next, t => ∀ a, (next a).QueryBound t
  | .requestProof next, t => ∀ x proof, (next x proof).QueryBound t

/-! **The view of a malicious verifier.** Its _view_ consists of what it was given at the start, the proofs so far with their instances, its hash queries with their answers, and the numbers that it sampled. -/
structure InstanceView (Key Instance Proof : Type) where
  key : Key
  proofs : List (Instance × Proof) := []
  trace : Trace := []
  randomDraws : List ℕ := []

/-! **The interaction with a malicious verifier.** Let three operations be given, which draw a number, answer a hash query, and prove an instance with a witness. The last two take a state and return the next one. All three are randomized oracle algorithms, or all are distributions. An _environment_ maps a view to an instance with a witness, or to nothing.

The _interaction_ starts from a number of remaining proofs, a view and a state. It answers the verifier's moves with these operations and extends the view. When the verifier requests a proof, the environment picks the instance and the witness from the view so far. The interaction ends, and returns the view, when the verifier stops, or when it requests a proof and none remains or the environment returns nothing. -/
def InstanceVerifier.steps {Key Instance Witness Proof State : Type}
    {m : Type → Type} [Monad m]
    (draw : (bound : ℕ) → m (Fin (bound + 1)))
    (answer : State → BitString → m (Digest × State))
    (prove : State → Instance → Witness → m (Proof × State))
    (environment :
      InstanceView Key Instance Proof → Option (Instance × Witness)) :
    InstanceVerifier Instance Proof → ℕ → InstanceView Key Instance Proof →
      State → m (InstanceView Key Instance Proof)
  | .stop, _, view, _ => pure view
  | .query input next, remaining, view, state => do
    let (a, state) ← answer state input
    (next a).steps draw answer prove environment remaining
      { view with trace := view.trace ++ [(input, a)] } state
  | .sample bound next, remaining, view, state => do
    let a ← draw bound
    (next a).steps draw answer prove environment remaining
      { view with randomDraws := view.randomDraws ++ [a.val] } state
  | .requestProof _, 0, view, _ => pure view
  | .requestProof next, remaining + 1, view, state =>
    match environment view with
    | none => pure view
    | some (x, u) => do
      let (proof, state) ← prove state x u
      (next x proof).steps draw answer prove environment remaining
        { view with proofs := view.proofs ++ [(x, proof)] } state

end Statements
