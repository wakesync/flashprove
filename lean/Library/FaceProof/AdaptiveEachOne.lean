-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/AdaptiveEachOne.lean: soundness at each variant against a prover that sees each decision gives, at one proof, soundness of one
proof checked at every variant (Face/Score's SoundAtEachWith): a prover of one proof is an adaptive prover that stops after it.
Generic: it holds for any argument system.
-/
import FaceProof.AdaptiveEach
import Face.Score
import HashCoreProof.Sh.PrintedSound

set_option autoImplicit false
noncomputable section
open scoped ENNReal
open MeasureTheory

namespace VerifiableInference.AdaptiveProverEach
open HashCore.Sh.Game (ro_run_bind ro_bind_assoc verifyEach_bind_run)
variable {P : Type}

/-- A prover of one proof, as an adaptive prover that sends it and stops. -/
def ofOne : RandomizedOracleAlgorithm (List Token × List Token × P) → AdaptiveProverEach P
  | .done e => .send e.1 e.2.1 e.2.2 fun _ => .stop
  | .query x next => .query x fun d => ofOne (next d)
  | .sample b next => .sample b fun d => ofOne (next d)

theorem ofOne_bound : ∀ (a : RandomizedOracleAlgorithm (List Token × List Token × P)) (q : ℕ), a.QueryBound q → (ofOne a).Bound q 1
  | .done _, _, _ => bound_send.2 ⟨0, rfl, fun _ => by cases ‹ℕ› <;> trivial⟩
  | .query _ _, 0, h => h.elim
  | .query _ next, q + 1, h => bound_query.2 ⟨q, rfl, fun d => ofOne_bound (next d) q (h d)⟩
  | .sample _ next, q, h => bound_sample.2 fun d => ofOne_bound (next d) q (by cases q <;> exact h d)

/-- The interaction with such a prover runs as the prover, then the checks at every variant. -/
theorem interactEach_ofOne_run {β : Type} (A : ArgumentSystem) (variants : List Token → List (List Token)) (c : Commitment) (h : Hash)
    (k : List (List Token × List Token × Bool) → RandomizedOracleAlgorithm β) :
    ∀ a : RandomizedOracleAlgorithm (List Token × List Token × A.Proof),
      ((A.interactEach variants c (ofOne a)).bind k).run h =
        (a.bind fun v => (A.verifyEach c ((variants v.1).map (·, v.2.1, v.2.2))).bind k).run h
  | .done v => by
    show (((A.verifyEach c ((variants v.1).map (·, v.2.1, v.2.2))).bind fun checked =>
      .done (((variants v.1).zip (checked.map (·.2.2))).map (fun entry => (entry.1, v.2.1, entry.2)) ++ [])).bind k).run h =
      ((A.verifyEach c ((variants v.1).map (·, v.2.1, v.2.2))).bind k).run h
    rw [ro_bind_assoc, verifyEach_bind_run, verifyEach_bind_run]
    show (k _).run h = (k _).run h
    congr 2
    simp only [List.map_map, List.append_nil, List.zip_map_right, Function.comp_def]
    induction variants v.1 with
    | nil => rfl
    | cons x xs ih => simp only [List.zip_cons_cons, List.map_cons, ih]; rfl
  | .query x next => interactEach_ofOne_run A variants c h k (next (h x))
  | .sample b next => by
    show (RandomizedOracleAlgorithm.sample b fun d => (A.interactEach variants c (ofOne (next d))).bind k).run h =
      (RandomizedOracleAlgorithm.sample b fun d => (next d).bind fun v => (A.verifyEach c ((variants v.1).map (·, v.2.1, v.2.2))).bind k).run h
    simp only [RandomizedOracleAlgorithm.run, interactEach_ofOne_run A variants c h k (next _)]

end VerifiableInference.AdaptiveProverEach

namespace VerifiableInference
open AdaptiveProverEach
open HashCore.Sh.Game (ro_run_bind)

/-- **One proof is an adaptive prover's first.** Soundness at each variant against a prover that sees each decision, with the bound
ε (queries, proofs), gives soundness of one proof checked at every variant with the bound ε (queries, 1). -/
theorem SoundAdaptiveAtEachWith.oneProof {A : ArgumentSystem} {eA : Commitment → QueryLog → Option A.Weights}
    {cA : A.Weights → List Token → List Token → Prop} {variants : List Token → List (List Token)} {ε : ℕ → ℕ → ℝ≥0∞}
    (sound : SoundAdaptiveAtEachWith A eA cA variants ε) : SoundAtEachWith A eA cA variants fun queries => ε queries 1 := by
  intro cq pq St com hc prover hp
  refine le_trans (le_of_eq ?_) (sound cq pq 1 St com hc (fun s => ofOne (prover s)) fun s => ofOne_bound _ _ (hp s))
  show Prob (com.withQueryLog.bind fun a => (prover a.1.2).bind fun v =>
      (A.verifyEach a.1.1 ((variants v.1).map (·, v.2.1, v.2.2))).bind fun r => .done (eA a.1.1 a.2, r)) _ =
    Prob (com.withQueryLog.bind fun a => (A.interactEach variants a.1.1 (ofOne (prover a.1.2))).bind fun r => .done (eA a.1.1 a.2, r)) _
  unfold Prob
  refine lintegral_congr fun h => ?_
  congr 1
  rw [ro_run_bind, ro_run_bind]
  congr 1
  funext a
  exact (interactEach_ofOne_run A variants a.1.1 h _ (prover a.1.2)).symm

end VerifiableInference
