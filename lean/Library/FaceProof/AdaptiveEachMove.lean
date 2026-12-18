-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/AdaptiveEachMove.lean: soundness at each variant against a prover that sees each decision moves to another system with the same
decisions at mapped prompts and proofs, when the map of prompts carries the variants of a prompt to the variants of its image
(the twin of SoundForAdaptiveProverWith.move for SoundAdaptiveAtEachWith). Generic: it holds for any two argument systems.
-/
import FaceProof.AdaptiveEach

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference.AdaptiveProverEach
variable {P : Type}

/-- The same prover at mapped prompts and proofs. -/
def map {P' : Type} (f : List Token → List Token) (g : P → P') : AdaptiveProverEach P → AdaptiveProverEach P'
  | .stop => .stop
  | .query x next => .query x fun d => map f g (next d)
  | .sample b next => .sample b fun d => map f g (next d)
  | .send p o π next => .send (f p) o (g π) fun d => map f g (next d)

/-- Mapping prompts and proofs keeps the bound on queries and proofs. -/
theorem Bound.map {P' : Type} (f : List Token → List Token) (g : P → P') :
    ∀ {a : AdaptiveProverEach P} {q n : ℕ}, a.Bound q n → (a.map f g).Bound q n
  | .stop, _, _, _ => by cases ‹ℕ› <;> trivial
  | .query _ _, _, _, h => let ⟨q', e, h⟩ := bound_query.1 h; bound_query.2 ⟨q', e, fun d => Bound.map f g (h d)⟩
  | .sample _ _, _, _, h => bound_sample.2 fun d => Bound.map f g (bound_sample.1 h d)
  | .send _ _ _ _, _, _, h => let ⟨n', e, h⟩ := bound_send.1 h; bound_send.2 ⟨n', e, fun d => Bound.map f g (h d)⟩

theorem sendAll_map {P' : Type} (f : List Token → List Token) (g : P → P') (o : List Token) (π : P) :
    ∀ (vs : List (List Token)) (rest : List Bool → AdaptiveProver P),
      (sendAll o π vs rest).map f g = sendAll o (g π) (vs.map f) fun bs => (rest bs).map f g
  | [], _ => rfl
  | v :: vs, rest => by
    show AdaptiveProver.send (f v) o (g π) (fun b => (sendAll o π vs fun bs => rest (b :: bs)).map f g) = _
    simp only [sendAll_map f g o π vs, List.map_cons]
    rfl

/-- Sending each variant in turn commutes with the map, where the map carries the variants of a prompt to those of its image. -/
theorem flat_map {P' : Type} {variantsA variantsB : List Token → List (List Token)} (f : List Token → List Token) (g : P → P')
    (hvar : ∀ p, variantsA (f p) = (variantsB p).map f) :
    ∀ a : AdaptiveProverEach P, (a.flat variantsB).map f g = (a.map f g).flat variantsA
  | .stop => rfl
  | .query x next => congrArg (AdaptiveProver.query x) (funext fun d => flat_map f g hvar (next d))
  | .sample b next => congrArg (AdaptiveProver.sample b) (funext fun d => flat_map f g hvar (next d))
  | .send p o π next => by
    show (sendAll o π (variantsB p) fun bs => flat variantsB (next bs)).map f g =
      sendAll o (g π) (variantsA (f p)) fun bs => flat variantsA ((next bs).map f g)
    rw [sendAll_map, hvar]
    exact congrArg _ (funext fun bs => flat_map f g hvar (next bs))

end VerifiableInference.AdaptiveProverEach

namespace VerifiableInference
open AdaptiveProverEach MeasureTheory

/-- **Soundness at each variant moves** to a system with the same decisions at a mapped prompt and proof, where the map of prompts
carries the variants of a prompt to the variants of its image, in order, and a claim at the image gives the claim at the prompt. The
error is unchanged. -/
theorem SoundAdaptiveAtEachWith.move {A B : ArgumentSystem} {eA : Commitment → QueryLog → Option A.Weights}
    {eB : Commitment → QueryLog → Option B.Weights} {cA : A.Weights → List Token → List Token → Prop}
    {cB : B.Weights → List Token → List Token → Prop} {variantsA variantsB : List Token → List (List Token)} {ε : ℕ → ℕ → ℝ≥0∞}
    (prompt : List Token → List Token) (proof : B.Proof → A.Proof)
    (hvar : ∀ p, variantsA (prompt p) = (variantsB p).map prompt)
    (same : ∀ h c p o π, (B.verify c p o π).evaluate h = (A.verify c (prompt p) o (proof π)).evaluate h)
    (claim : ∀ h c log p o π w, (B.verify c p o π).evaluate h = true → eA c log = some w → cA w (prompt p) o →
      ∃ w', eB c log = some w' ∧ cB w' p o)
    (sound : SoundAdaptiveAtEachWith A eA cA variantsA ε) : SoundAdaptiveAtEachWith B eB cB variantsB ε := by
  intro cq pq n St com hc prover hp
  refine le_trans (lintegral_mono fun h => ?_) (sound cq pq n St com hc (fun s => (prover s).map prompt proof) fun s => (hp s).map _ _)
  show eventProbability ((com.withQueryLog.bind fun x => (B.interactEach variantsB x.1.1 (prover x.1.2)).bind fun r =>
      .done (eB x.1.1 x.2, r)).run h) _ ≤
    eventProbability ((com.withQueryLog.bind fun x => (A.interactEach variantsA x.1.1 ((prover x.1.2).map prompt proof)).bind fun r =>
      .done (eA x.1.1 x.2, r)).run h) _
  rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
  refine ManyProofsKit.ep_bind_le fun x => ?_
  rw [ep_map, ep_map, interactEach_flat, interactEach_flat, ← flat_map prompt proof hvar]
  refine interact_move prompt proof h _ (same h _) _ _ _ ?_
  rintro r all ⟨p, o, mem, bad⟩
  obtain ⟨π, yes⟩ := all _ mem
  exact ⟨prompt p, o, List.mem_map.2 ⟨_, mem, rfl⟩, fun ⟨w, hw, hc⟩ => bad (claim h _ _ _ _ π w yes hw hc)⟩

/-- The same with prompts unchanged: a system whose decisions are the first one's, at a mapped proof (as a compiled system's are). -/
theorem SoundAdaptiveAtEachWith.sameDecisions {A B : ArgumentSystem} {eA : Commitment → QueryLog → Option A.Weights}
    {eB : Commitment → QueryLog → Option B.Weights} {cA : A.Weights → List Token → List Token → Prop}
    {cB : B.Weights → List Token → List Token → Prop} {variants : List Token → List (List Token)} {ε : ℕ → ℕ → ℝ≥0∞}
    (proof : B.Proof → A.Proof)
    (same : ∀ h c p o π, (B.verify c p o π).evaluate h = (A.verify c p o (proof π)).evaluate h)
    (claim : ∀ h c log p o π w, (B.verify c p o π).evaluate h = true → eA c log = some w → cA w p o →
      ∃ w', eB c log = some w' ∧ cB w' p o)
    (sound : SoundAdaptiveAtEachWith A eA cA variants ε) : SoundAdaptiveAtEachWith B eB cB variants ε :=
  SoundAdaptiveAtEachWith.move id proof (fun p => (List.map_id _).symm) same claim sound

end VerifiableInference
