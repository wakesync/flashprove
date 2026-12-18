-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnOnce.lean: many proofs under roots, with one choice of secrets for all proofs of a run. -/
import KL.FinalRoomsRoots
namespace KL.Final
open KL.Bond KL.Cards FlashProve FlashProve.Compiler VerifiableInference ManyProofsKit
open scoped ENNReal
section
variable {F R R' W S : Type}
/-- As Bond.RepliesAfter, but one choice of weights must serve all accepted proofs of a run. -/
def RepliesOnce (A : ArgumentSystem) (variants : List Token → List (List Token)) (hold : Commitment → Commitment → F → Test) (r : Bond.Reader R)
    (claim : R → W → List Token → List Token → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (q q' q'' n : ℕ) (St St' : Type) (teller : Alg (Commitment × St)) (planner : St → Alg ((Commitment × F) × St')) (prover : St' → AdaptiveProverEach A.Proof),
    teller.QueryBound q → (∀ s, (planner s).QueryBound q') → (∀ s, (prover s).Bound q'' n) →
    Prob (teller.withQueryLog.bind fun x => (planner x.1.2).bind fun y => (hold x.1.1 y.1.1 y.1.2).asExperimentStep.bind fun ok =>
        (A.interactEach variants y.1.1 (prover y.2)).bind fun checked => .done (r x.1.1 x.2, ok, checked))
      {z | z.2.1 = true ∧ ∀ one : Option W, ∃ prompt output, (prompt, output, true) ∈ z.2.2 ∧ ¬∃ x ∈ z.1, ∃ w ∈ one, claim x w prompt output} ≤ ε (q + q' + q'') n
/-- As Bond.VerdictsAfter, with one choice of weights and safeguard for the run. -/
def VerdictsOnce (A : BitCheck) (variants : List Token → List (List Token)) (tie : Ids → Ids → F → Test) (r : Bond.Reader R) (r' : Bond.Reader R')
    (Right : R → R' → W → S → List Token → List Token → A.Reading → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (q q' q'' n : ℕ) (St St' : Type) (teller : Alg (Ids × St)) (planner : St → Alg ((Ids × F) × St')) (provider : St' → AdaptiveParty _ _),
    teller.QueryBound q → (∀ s, (planner s).QueryBound q') → (∀ s, (provider s).Bound q'' n) →
    Prob (teller.withQueryLog.bind fun x => (planner x.1.2).bind fun y => (tie x.1.1 y.1.1 y.1.2).asExperimentStep.bind fun ok =>
        ((provider y.2).interact (A.answer variants y.1.1)).bind fun checked => .done (r x.1.1.1 x.2, r' x.1.1.2 x.2, ok, checked))
      {z | z.2.2.1 = true ∧ ∀ one : Option W × Option S, ∃ prompt output files evidence each readings variant,
        ((prompt, output, files, evidence), each, readings) ∈ z.2.2.2 ∧ (variant, true) ∈ each ∧
        ∃ v ∈ readings (A.slot files), ¬∃ x ∈ z.1, ∃ y ∈ z.2.1, ∃ w ∈ one.1, ∃ s ∈ one.2, Right x y w s variant output v} ≤ ε (q + q' + q'') n
variable {ε' δ : ℕ → ℝ≥0∞} {r : Bond.Reader R} {r' : Bond.Reader R'}
theorem Proof.verdictsOnce {tie : Ids → Ids → F → Test} {e : Bond.Reader W} {e' : Bond.Reader S} {Rel} (ties : Bond.Ties tie r r' e e' Rel ε')
    {A : BitCheck} {variants Right ε} (still : Stable r r' δ) (sound : VerdictsSoundAdaptiveAtEach A variants e e' Right ε) (up : Monotone ε' ∧ Monotone δ) :
    VerdictsOnce A variants tie r r' (fun x y w s prompt output v => Rel x y w s ∧ Right w s prompt output v)
      fun q n => ε (q + 1) n + ε' (q + 1) + δ q := fun m m' m'' n St St' a b c ha hb hc => by
  refine (Bond.late ties still (·.1) (·.1) ha (fun x => hb x.2) _ (fun _ y => (y.1.1, y.2)) _ fun h x y l l' u v tied => ?_).trans
    (add_le_add (add_le_add ((sound (m + m' + 1) m'' n _ _ (qb_joint ha (fun x => hb x.2) _) c hc).trans_eq (by rw [add_right_comm])) (up.1 (by omega))) (up.2 (by omega)))
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]
  refine Bond.ep_bind_le fun z => ep_pure_le fun ⟨ok, all⟩ => ?_
  obtain ⟨p, o, fs, ev, each, rs, t, m₁, m₂, k, rd, wrong⟩ := all (e y.1.1.1 l', e' y.1.1.2 l')
  refine ⟨p, o, fs, ev, each, rs, t, m₁, m₂, k, rd, fun ⟨w, a, s, b, right⟩ => wrong ?_⟩
  obtain ⟨c, d, f, g, rel⟩ := tied ok w a s b
  exact ⟨c, u ▸ d, f, v ▸ g, w, a, s, b, rel, right⟩
theorem Proof.repliesOnce {A : ArgumentSystem} {hold : Commitment → Commitment → F → Test} {e : Bond.Reader A.Weights} {claim Same variants ε}
    (j : Bond.Holds hold r e Same ε') (still : Stable r r' δ) (sound : SoundAdaptiveAtEachWith A e claim variants ε) (up : Monotone ε' ∧ Monotone δ) :
    RepliesOnce A variants hold r (fun x w prompt output => Same x w ∧ claim w prompt output)
      fun q n => ε (q + 1) n + ε' (q + 1) + δ q := fun m m' m'' n St St' a b c ha hb hc => by
  refine (Bond.late j.first still.first (fun x => (x.1, x.1)) (fun y => ((y.1.1, y.1.1), y.1.2)) ha (fun x => hb x.2) _ (fun _ y => (y.1.1, y.2)) _ fun h x y l l' u _ tied => ?_).trans
    (add_le_add (add_le_add ((sound (m + m' + 1) m'' n _ _ (qb_joint ha (fun x => hb x.2) _) c hc).trans_eq (by rw [add_right_comm])) (up.1 (by omega))) (up.2 (by omega)))
  simp only [bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]
  refine Bond.ep_bind_le fun z => ep_pure_le fun ⟨ok, all⟩ => ?_
  obtain ⟨p, o, m₁, wrong⟩ := all (e y.1.1 l')
  refine ⟨p, o, m₁, fun ⟨w, a, right⟩ => wrong ?_⟩
  obtain ⟨c, d, -, -, rel⟩ := tied ok w a () rfl
  exact ⟨c, u.trans d, w, a, rel, right⟩
end
end KL.Final
