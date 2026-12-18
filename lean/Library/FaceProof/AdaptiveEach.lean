-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/AdaptiveEach.lean: a prover that sees each decision, when each proof is checked at several variants of its prompt,
as a prover that sends each variant as a proof of its own.
-/
import Face.AdaptiveEach
import FaceProof.AdaptiveGame

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference.AdaptiveProverEach
open AdaptiveProver
variable {P : Type}

theorem bound_sample {b : ℕ} {next : Fin (b + 1) → AdaptiveProverEach P} {q n : ℕ} :
    (AdaptiveProverEach.sample b next).Bound q n ↔ ∀ d, (next d).Bound q n := by
  cases q <;> cases n <;> rfl

theorem bound_query {x : BitString} {next : Digest → AdaptiveProverEach P} {q n : ℕ} :
    (AdaptiveProverEach.query x next).Bound q n ↔ ∃ q', q = q' + 1 ∧ ∀ d, (next d).Bound q' n := by
  cases q with
  | zero => exact ⟨fun h => by cases n <;> exact h.elim, fun ⟨_, e, _⟩ => nomatch e⟩
  | succ q => exact ⟨fun h => ⟨q, rfl, by cases n <;> exact h⟩, fun ⟨_, e, h⟩ => by cases e; cases n <;> exact h⟩

theorem bound_send {p o : List Token} {π : P} {next : List Bool → AdaptiveProverEach P} {q n : ℕ} :
    (AdaptiveProverEach.send p o π next).Bound q n ↔ ∃ n', n = n' + 1 ∧ ∀ d, (next d).Bound q n' := by
  cases n with
  | zero => exact ⟨fun h => by cases q <;> exact h.elim, fun ⟨_, e, _⟩ => nomatch e⟩
  | succ n => exact ⟨fun h => ⟨n, rfl, by cases q <;> exact h⟩, fun ⟨_, e, h⟩ => by cases e; cases q <;> exact h⟩

/-- One proof sent at each variant in turn, then the rest with all their decisions. -/
def sendAll (o : List Token) (π : P) : List (List Token) → (List Bool → AdaptiveProver P) → AdaptiveProver P
  | [], rest => rest []
  | v :: vs, rest => .send v o π fun b => sendAll o π vs fun bs => rest (b :: bs)

/-- The prover for single proofs that sends each proof at each of its variants. -/
def flat (variants : List Token → List (List Token)) : AdaptiveProverEach P → AdaptiveProver P
  | .stop => .stop
  | .query x next => .query x fun d => flat variants (next d)
  | .sample b next => .sample b fun d => flat variants (next d)
  | .send p o π next => sendAll o π (variants p) fun bs => flat variants (next bs)

theorem bind_done_right {α : Type} (a : RandomizedOracleAlgorithm α) : a.bind (fun x => .done x) = a := by
  induction a with
  | done r => rfl
  | query i nx ih => exact congrArg (RandomizedOracleAlgorithm.query i) (funext ih)
  | sample b nx ih => exact congrArg (RandomizedOracleAlgorithm.sample b) (funext ih)

theorem interact_sendAll (A : ArgumentSystem) (c : Commitment) (o : List Token) (π : A.Proof) :
    ∀ (vs : List (List Token)) (rest : List Bool → AdaptiveProver A.Proof),
      A.interact c (sendAll o π vs rest) =
        (A.verifyEach c (vs.map (·, o, π))).bind fun checked =>
          (A.interact c (rest (checked.map (·.2.2)))).bind fun others =>
            .done ((vs.zip (checked.map (·.2.2))).map (fun entry => (entry.1, o, entry.2)) ++ others)
  | [], rest => (bind_done_right _).symm
  | v :: vs, rest => by
    show ((A.verify c v o π).asExperimentStep.bind fun b =>
        (A.interact c (sendAll o π vs fun bs => rest (b :: bs))).bind fun r => .done ((v, o, b) :: r)) =
      ((A.verify c v o π).asExperimentStep.bind fun b =>
        (A.verifyEach c (vs.map (·, o, π))).bind fun others => .done ((v, o, b) :: others)).bind _
    rw [ManyProofsKit.bind_assoc]
    refine congrArg _ (funext fun b => ?_)
    rw [interact_sendAll A c o π vs, ManyProofsKit.bind_assoc, ManyProofsKit.bind_assoc]
    refine congrArg _ (funext fun checked => ?_)
    rw [ManyProofsKit.bind_done, ManyProofsKit.bind_assoc]
    rfl

theorem interactEach_flat (A : ArgumentSystem) (variants : List Token → List (List Token)) (c : Commitment) :
    ∀ a : AdaptiveProverEach A.Proof, A.interactEach variants c a = A.interact c (a.flat variants)
  | .stop => rfl
  | .query x next => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => interactEach_flat A variants c (next d))
  | .sample b next => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => interactEach_flat A variants c (next d))
  | .send p o π next => by
    show (A.verifyEach c ((variants p).map (·, o, π))).bind (fun checked =>
        (A.interactEach variants c (next (checked.map (·.2.2)))).bind fun others =>
          .done (((variants p).zip (checked.map (·.2.2))).map (fun entry => (entry.1, o, entry.2)) ++ others)) =
      A.interact c (sendAll o π (variants p) fun bs => flat variants (next bs))
    rw [interact_sendAll]
    refine congrArg _ (funext fun checked => ?_)
    rw [interactEach_flat A variants c (next _)]

end VerifiableInference.AdaptiveProverEach
