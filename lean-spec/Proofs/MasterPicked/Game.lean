-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.MasterPicked.Contents
import Proofs.Picked.Sound

open scoped Proofs.Conditions

/-! Soundness for any files gives soundness for any files under master commitments. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.MasterPicked
open Statements
open Proofs.Picked (picked extractors Offer replyAt RightReply)
open KL.Final (rowsUnder errorOfABond)
open FlashProve.Compiler (collisionError)
variable {α β γ ρ₀ ρ₁ : Type}

theorem Sure.late_page {test : α × β → KL.Bond.Test} {good ε} (sure : Sure test good ε) (told : α → Commitment × Commitment)
    {a : RandomizedAlgorithm α} {b : α → RandomizedAlgorithm β} {m n} (ha : a.QueryBound m) (hb : ∀ x, (b x).QueryBound n)
    (k₀ : α × Trace → β × Trace → RandomizedAlgorithm ρ₀) (f : α → β → γ) (k₁ : γ × Trace → RandomizedAlgorithm ρ₁) {E₀ E₁ B} {r₀} (safe : r₀ ∉ E₀)
    (bound : ∀ c : RandomizedAlgorithm γ, c.QueryBound (m + n) → Prob (c.withTrace >>= k₁) E₁ ≤ B)
    (covers : ∀ h x y l l', rowsUnder (told x).1 l = rowsUnder (told x).1 l' → rowsUnder (told x).2 l = rowsUnder (told x).2 l' →
      ((test (x, y)).evaluate h = true → good (x, y) l') → ∀ t, l' = l ++ t →
      ((k₀ (x, l) (y, t)).run h).toOuterMeasure E₀ ≤ ((k₁ (f x y, l')).run h).toOuterMeasure E₁) :
    Prob (a.withTrace >>= fun x => (b x.1).withTrace >>= k₀ x) E₀ ≤ B + ε (m + n) + 4 * collisionError (m + n) := by
  replace ha := (RandomizedAlgorithm.queryBound_toSrc ..).2 ha
  replace hb x := (RandomizedAlgorithm.queryBound_toSrc ..).2 (hb x)
  rw [← prob_toSrc]
  refine (sure.late told ha hb (fun h z => if z.2.2.1 <+: z.2.2.2 then (k₀ (z.1, z.2.2.1) (z.2.1, z.2.2.2.drop z.2.2.1.length)).run h else .pure r₀)
    (fun h => ?_) f (fun x => (k₁ x).toSrc) (E₁ := E₁) fun h x y l l' u v w => ?_).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  · simp only [RandomizedAlgorithm.run_toSrc, KL.Bond.stages, VerifiableInference.ManyProofsKit.run_bind, VerifiableInference.ManyProofsKit.run_done,
      RandomizedAlgorithm.run_withTrace_toSrc, RandomizedAlgorithm.run_bind, PMF.pure_bind, PMF.bind_bind, List.prefix_append, if_true, List.drop_left]
  · dsimp only
    split
    · rename_i p
      rw [RandomizedAlgorithm.run_toSrc]; exact covers h x y l l' u v w _ (List.prefix_iff_eq_append.1 p).symm
    · exact (VerifiableInference.ManyProofsKit.ep_pure_zero safe).trans_le zero_le
  · have few := VerifiableInference.ManyProofsKit.qb_bind ha fun x => VerifiableInference.ManyProofsKit.qb_bind (n := 0) (f := fun y => .done (f x y)) (hb x) fun _ => trivial
    have := bound (.ofSrc _) ((RandomizedAlgorithm.queryBound_toSrc ..).1
      ((congrArg (VerifiableInference.RandomizedOracleAlgorithm.QueryBound · _) (RandomizedAlgorithm.toSrc_ofSrc _)).mpr few))
    rw [← prob_toSrc, RandomizedAlgorithm.toSrc_bind, RandomizedAlgorithm.toSrc_withTrace, RandomizedAlgorithm.toSrc_ofSrc] at this
    exact this

/-- Bits pass only if the proof names the one commitment to a safeguard. -/
def whenNamed : Game where
  Commitments := Commitment × Commitment
  Message := Offer PickedVerifierDescription.iop
  Reply := List (List Token) × Bool
  replyTo := fun (C, C') ⟨F, r, proof, b⟩ => do
    unless ← F.validateDigests do return ([], false)
    let named := proof.2.2.safeguardCommitment
    let (prompts, yes) ← F.iop.bothChecks C named r proof b
    pure (prompts, named = C' && yes)
  Wins c Q run := ∃ x ∈ run, ¬ RightReply _ extractors.weights extractors.safeguard c.1 [c.2] Q x.1 x.2

theorem whenNamed_hard : whenNamed.Hard errorForAnyProtocol := by
  let g (c : Commitment × Commitment) (m : whenNamed.Message) (r : List (List Token) × Bool) := (r.1, decide (m.2.2.1.2.2.safeguardCommitment = c.2) && r.2)
  let reply h (c : Commitment × Commitment) m := g c m (replyAt PickedVerifierDescription.validateDigests _ h c.1 m)
  rw [show errorForAnyProtocol = errorWithSafeguards 1 from funext₂ fun _ _ => by simp [errorWithSafeguards]]
  refine Proofs.Picked.hard_of_rare (G := whenNamed) (reply := reply) (bad := fun h c Q m => ¬ RightReply _ extractors.weights extractors.safeguard c.1 [c.2] Q m (reply h c m))
    (Judges.reduce (Proofs.Picked.picked_sound Commitment ([·]) 1 fun _ => le_rfl) fun c m => .inr ⟨m, g c m, fun h => ⟨rfl, fun Q => mt fun all x yes => ?_⟩⟩) ?_ ?_
  · exact (all x yes).imp fun w => And.imp_right (And.imp_right fun k n => (k n).imp fun _ => And.imp_right fun k u => k (Bool.and_eq_true_iff.1 u).2)
  · rintro h ⟨C, C'⟩ ⟨F, r, π, b⟩
    refine (DeterministicAlgorithm.evaluate_bind ..).trans ?_
    simp only [reply, g, replyAt]
    cases F.validateDigests.evaluate h
    · exact Prod.ext rfl (Bool.and_false _).symm
    refine (DeterministicAlgorithm.evaluate_bind h (F.iop.bothChecks ..) _).trans ?_
    rw [Proofs.Picked.bothAt_named]; rfl
  · rintro h c Q l ⟨_, mem, bad⟩
    obtain ⟨m, i, rfl⟩ := List.mem_map.1 mem
    exact ⟨m, i, bad⟩

theorem underMaster {ε} (sound : whenNamed.Hard ε) :
    SoundForAnyVerifierDescriptionUnderMaster contentsOf extractors fun n k => ε n k + errorOfABond n + 4 * collisionError n := by
  intro n₁ n₂ n₃ k State first second third b₁ b₂ b₃
  let X := (Commitment × State) × (Commitment × Commitment) × EqualityProof × Option PickedEquality × State
  have sure := sure_told (X := X) (e := Proofs.Picked.looseWeights) (value := fun _ w => w.1) weights_under
    (·.1.1) (·.2.1.1) fun x => sentOf x.2.2.2.1 x.2.2.1
  refine le_trans (sure.late_page (fun x => (x.1, x.1)) (b := fun x => second x.2) b₁ (fun x => b₂ x.2) _ (fun _ y => (y.1, y.2.2.2)) _
    (r₀ := True) (fun k => k trivial) (fun c few => sound _ n₃ k State c third few b₃) ?_) ?_
  · rintro h ⟨M, _⟩ ⟨⟨C, C'⟩, π, G, state⟩ l _ still - good t rfl
    simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind,
      Proofs.Picked.bind_pure_measure]
    refine MeasureTheory.measure_mono fun run bad => by_contra fun all => bad fun ok F r proof b prompts yes mem x i => ?_
    replace ok := pickedCheck_of h ok
    obtain ⟨w, found, valid, rest⟩ := (not_not.1 fun z => all ⟨_, mem, z⟩) x i
    obtain ⟨_, found', same⟩ := Option.map_eq_some_iff.1 ((Proofs.Picked.mem_weights F).1 found)
    exact ⟨w, found, hold_of still (same ▸ good ok _ rfl _ _ found' :), valid, fun z => z ▸ rest (List.mem_singleton.2 z)⟩
  · have up : Monotone errorOfABond := fun _ _ _ => by unfold errorOfABond collisionError; gcongr
    exact add_le_add (add_le_add le_rfl (up (by omega))) (mul_le_mul' le_rfl (KL.Cards.Rooted.grows.2 (by omega)))

end Proofs.MasterPicked
