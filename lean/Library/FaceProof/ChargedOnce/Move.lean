-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/Move.lean: the game with files counted by kind moves to a system with the same decisions, to coarser counts and to larger errors; at the number of proofs it is the game without counts.
-/
import Face.ChargedOnce

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace VerifiableInference
open AdaptiveProverEach MeasureTheory

/-- Files that are read off other files are no more. -/
theorem AdaptiveProverEach.HandsAtMost.carried {P P' F F' : Type} [DecidableEq F] [DecidableEq F'] {file : List Token → P → Option F} {file' : List Token → P' → Option F'}
    (f : List Token → List Token) (g : P → P') (φ : F → F') (off : ∀ p π, ∀ x ∈ file' (f p) (g π), ∃ y ∈ file p π, φ y = x) {most : ℕ} :
    ∀ {a : AdaptiveProverEach P} {s : Finset F} {s' : Finset F'}, s' ⊆ s.image φ → a.HandsAtMost file most s → (a.map f g).HandsAtMost file' most s'
  | .stop, _, _, _, _ => trivial
  | .query _ _, _, _, sub, h => fun d => HandsAtMost.carried f g φ off sub (h d)
  | .sample _ _, _, _, sub, h => fun d => HandsAtMost.carried f g φ off sub (h d)
  | .send p _ π _, s, s', sub, h => by
    have more : s' ∪ (file' (f p) (g π)).toFinset ⊆ (s ∪ (file p π).toFinset).image φ := fun x m => by
      rcases Finset.mem_union.1 m with m | m
      · exact Finset.image_subset_image Finset.subset_union_left (sub m)
      · obtain ⟨y, my, rfl⟩ := off p π x (Option.mem_toFinset.1 m)
        exact Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Option.mem_toFinset.2 my))
    exact ⟨((Finset.card_le_card more).trans Finset.card_image_le).trans h.1, fun d => HandsAtMost.carried f g φ off more (h.2 d)⟩

theorem AdaptiveProverEach.handsFew {P F : Type} [DecidableEq F] (file : List Token → P → Option F) :
    ∀ (a : AdaptiveProverEach P) (q n most : ℕ) (s : Finset F), a.Bound q n → s.card + n ≤ most → a.HandsAtMost file most s
  | .stop, _, _, _, _, _, _ => trivial
  | .query _ next, _, n, most, s, b, l => let ⟨q, _, b⟩ := bound_query.1 b; fun d => handsFew file (next d) q n most s (b d) l
  | .sample _ next, q, n, most, s, b, l => fun d => handsFew file (next d) q n most s (bound_sample.1 b d) l
  | .send p _ π next, q, _, most, s, b, l => by
    obtain ⟨n, rfl, b⟩ := bound_send.1 b
    have one : (s ∪ (file p π).toFinset).card ≤ s.card + 1 := (Finset.card_union_le _ _).trans (by cases file p π <;> simp)
    exact ⟨by omega, fun d => handsFew file (next d) q n most _ (b d) (by omega)⟩

theorem AdaptiveProverEach.handsNone {P F : Type} [DecidableEq F] {file : List Token → P → Option F} (no : ∀ p π, file p π = none) (most : ℕ) :
    ∀ a : AdaptiveProverEach P, a.HandsAtMost file most ∅
  | .stop => trivial
  | .query _ next => fun d => handsNone no most (next d)
  | .sample _ next => fun d => handsNone no most (next d)
  | .send p _ π next => by
    refine ⟨by simp [no], fun d => ?_⟩
    rw [no, Option.toFinset_none, Finset.union_empty]
    exact handsNone no most (next d)

variable {Kind F F' : Type} {A B : ArgumentSystem} {eA : Commitment → QueryLog → Option A.Weights} {eB : Commitment → QueryLog → Option B.Weights}
  {cA : A.Weights → List Token → List Token → Prop} {cB : B.Weights → List Token → List Token → Prop} {variantsA variantsB : List Token → List (List Token)}
  {fileA : Kind → List Token → A.Proof → Option F'} {fileB : Kind → List Token → B.Proof → Option F} {ε ε' : ℕ → ℕ → (Kind → ℕ) → ℝ≥0∞}

/-- SoundAdaptiveAtEachWith.move, where the files at the image are read off the files at the source. -/
theorem SoundAdaptiveByKinds.move (prompt : List Token → List Token) (proof : B.Proof → A.Proof) (φ : Kind → F → F')
    (hvar : ∀ p, variantsA (prompt p) = (variantsB p).map prompt)
    (same : ∀ h c p o π, (B.verify c p o π).evaluate h = (A.verify c (prompt p) o (proof π)).evaluate h)
    (claim : ∀ h c log p o π w, (B.verify c p o π).evaluate h = true → eA c log = some w → cA w (prompt p) o → ∃ w', eB c log = some w' ∧ cB w' p o)
    (off : ∀ kind p π, ∀ x ∈ fileA kind (prompt p) (proof π), ∃ y ∈ fileB kind p π, φ kind y = x)
    (sound : SoundAdaptiveByKinds A eA cA variantsA fileA ε) : SoundAdaptiveByKinds B eB cB variantsB fileB ε := by
  intro cq pq n most St com hc prover hp hf
  refine le_trans (lintegral_mono fun h => ?_) (sound cq pq n most St com hc (fun s => (prover s).map prompt proof) (fun s => (hp s).map _ _)
    fun s kind => (hf s kind).carried prompt proof (φ kind) (off kind) (Finset.empty_subset _))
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

/-- Against any prover: as many files as proofs, and none of the kinds that never come. -/
theorem SoundAdaptiveByKinds.any (sound : SoundAdaptiveByKinds A eA cA variantsA fileA ε) (never : Kind → Prop) [DecidablePred never]
    (no : ∀ kind, never kind → ∀ p π, fileA kind p π = none) :
    SoundAdaptiveAtEachWith A eA cA variantsA fun q n => ε q n fun kind => if never kind then 0 else n :=
  fun cq pq n St com hc prover hp => sound cq pq n _ St com hc prover hp fun s kind => by
    split
    · next z => exact handsNone (no kind z) _ _
    · exact handsFew _ _ pq n n ∅ (hp s) (by simp)

end VerifiableInference
