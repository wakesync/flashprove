-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Protocols
import Proofs.Bridge.Forms
import Proofs.Bridge.Batches
import Proofs.Bridge.Stated.SlotChecks
import Proofs.Stated.PublishedSlots
import Proofs.Stated.PublishedGamesSlots
import Proofs.Steps.SoundGames
import Proofs.Extra.SharpGames
import Proofs.Core.HidesPick
/-! The theorems on slots and commitments say what their earlier forms say. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge.Slots
variable {P : HolographicProtocol}
theorem batch_eq (C C' D s) (π : P.slim.Proof) : P.slim.checkBatch C C' π = P.checkBatch π.layout π.key (C, C') (π.shared.old D s) :=
  (Surface.checkBatch_new C C' (π.old D s)).symm.trans (checkBatch_eq ..)
theorem full_eq (C C' r s o) (π : P.slim.Proof) : P.slim.checkAll C C' r π (s, o) = P.checkAll C C' r (oldProof (π.old C' s)) o := (Surface.checkAll_old ..).symm.trans (checkAll_eq ..)
theorem full_new (C C' r o) (π : P.Proof) : P.checkAll C C' r π o = (do guard (π.strings.safeguardCommitment = C'); P.slim.checkAll C C' r (newProof π).new (π.strings.slotString, o)) :=
  (checkAll_eq C C' r (newProof π) o).symm.trans (Surface.checkAll_new ..)
theorem passes_new {C C' r o h} {π : P.Proof} : (P.checkAll C C' r π o).Passes h ↔ π.strings.safeguardCommitment = C' ∧ (P.slim.checkAll C C' r (newProof π).new (π.strings.slotString, o)).Passes h := by
  rw [full_new]; by_cases e : π.strings.safeguardCommitment = C'
  · simp [guard, e]
  · exact iff_of_false (by simp only [guard, e, if_false]; exact nofun) fun k => e k.1
theorem without_eq (C C' x D s) (π : P.slim.Proof) : P.slim.checkWithoutMessages C C' x π = P.checkWithoutMessages C C' x (oldProof (π.old D s)) := by
  unfold Surface.HolographicIOP.checkWithoutMessages; rw [batch_eq C C' D s]; rfl
theorem bits_eq (C D r s) (π : P.slim.Proof) : decides (P.slim.checkWithoutBits C D r π s) = P.verify C (r.score :: r.prompt) r.output (oldProof (π.old D s)) := by
  unfold Surface.HolographicIOP.checkWithoutBits; rw [batch_eq C D D s]; rfl
theorem digest_eq (C C' D s) (π : P.slim.Proof) : P.slim.batchDigest C C' π = P.batchDigest (C, C') (oldProof (π.old D s)) := by
  unfold Surface.HolographicIOP.batchDigest; rw [batch_eq C C' D s]
  exact bind_congr fun | none => rfl | some (_, _, _, ⟨_, []⟩) => rfl | some (_, _, _, ⟨_, _ :: _⟩) => rfl
abbrev Digested (P : Surface.HolographicIOP) := P.Proof × Bytes × (Commitment × ProofRequest × Bytes ⊕ SlotRequest)
def oldDigested : Digested P.slim → P.DigestSubmission
  | (π, d, .inl (D, r, s)) => (oldProof (π.old D s), d, .inl r)
  | (π, d, .inr x) => (oldProof (π.old 0 []), d, .inr x)
def newDigested : P.DigestSubmission → Digested P.slim
  | (π, d, .inl r) => ((newProof π).new, d, .inl (π.strings.safeguardCommitment, r, π.strings.slotString))
  | (π, d, .inr x) => ((newProof π).new, d, .inr x)
theorem byDigest_old (C C' y) : P.respondByDigest C C' (oldDigested y) = P.slim.respondByDigest C C' y := by
  rcases y with ⟨π, d, ⟨D, r, s⟩ | x⟩
  · simp only [Surface.HolographicIOP.respondByDigest, digest_eq C D D s, bits_eq]; rfl
  · simp only [Surface.HolographicIOP.respondByDigest, digest_eq C C' 0 [], without_eq C C' x 0 []]; rfl
theorem byDigest_new (C C' y) : P.slim.respondByDigest C C' (newDigested y) = P.respondByDigest C C' y := by
  rcases y with ⟨⟨p, key, π⟩, d, r | x⟩
  · exact (byDigest_old ..).symm
  · simp only [newDigested, Surface.HolographicIOP.respondByDigest, digest_eq C C' π.safeguardCommitment π.slotString, without_eq C C' x π.safeguardCommitment π.slotString]; rfl
theorem withBits_eq {S : PublishedProtocols} (C) (x : S.new.Submission) : S.respondWithBits C (oldSubmission x) = S.new.respondWithBits C x := by
  unfold Surface.PublishedProtocols.respondWithBits; dsimp only; rw [← respond_eq]; erw [without_eq _ _ _ x.safeguardCommitment x.part.1]; rfl
theorem split_iff {φ₀ : AuxiliaryFiles → PublishedExtractors → Prop} {φ : AuxiliaryFiles → Surface.PublishedExtractors → Prop} (k : ∀ files X, φ₀ files X ↔ φ files X.new) :
    (∃ X : PublishedExtractors, X.Interoperable ∧ ∀ files, (publishedProtocols files).AreKnowledgeSound X ∧ φ₀ files X) ↔
      ∃ X, ∀ files, (Surface.publishedProtocols files).AreRefinedKnowledgeSound X ∧ φ files X := by
  refine ⟨fun ⟨X, a, b⟩ => ⟨X.new, fun files => ⟨refined_iff.1 ⟨a, (b files).1⟩, (k ..).1 (b files).2⟩⟩, fun ⟨X, b⟩ => ?_⟩
  rw [← X.new_old] at b
  exact ⟨X.old, (refined_iff.2 (b fun _ => none).1).1, fun files => ⟨(refined_iff.2 (b files).1).2, (k ..).2 (b files).2⟩⟩
/-- A game with an adaptive second stage, won by the list of replies. -/
theorem lists_iff' {C M M₀ Y : Type} {tC tP k} {ε : ℝ≥0∞} (m : M → M₀) (m' : M₀ → M) {v : C → M → DeterministicAlgorithm Y} {v₀ : C → M₀ → DeterministicAlgorithm Y}
    {W : C → Trace → List (M × Y) → Prop} {W₀ : C → Trace → List (M₀ × Y) → Prop} (a : ∀ c x, v₀ c (m x) = v c x) (a' : ∀ c x, v c (m' x) = v₀ c x)
    (b : ∀ c tr l, W₀ c tr (l.map (Prod.map m id)) ↔ W c tr l) (b' : ∀ c tr l, W c tr (l.map (Prod.map m' id)) ↔ W₀ c tr l) :
    (∀ A : StatefulAdversary Unit C tC (BoundedAdaptive tP k M₀ Y), Prob (do
        let ((c, state), tr) ← (A.committer ()).val.withTrace
        let l ← (A.prover state).val.run (v₀ c)
        pure (W₀ c tr l)) {won | won} ≤ ε) ↔
      ∀ A : Surface.StatefulAdversary Unit C tC (Surface.BoundedAdaptive tP k M Y), Prob (do
        let ((c, state), tr) ← (A.firstStage ()).val.withTrace
        let l ← (A.secondStage state).val.submissions (v c)
        pure (W c tr l)) {won | won} ≤ ε := by
  refine ⟨fun h A => le_of_eq_of_le (congrArg (Prob · _) (bind_congr fun ((c, st), tr) => ?_)) (h ⟨_, A.firstStage, fun s => ⟨(A.secondStage s).1.old m, (bound_old m).2 (A.secondStage s).2⟩⟩),
    fun h A => le_of_eq_of_le (congrArg (Prob · _) (bind_congr fun ((c, st), tr) => ?_)) (h ⟨_, A.committer, fun s => ⟨(A.prover s).1.new m', (bound_new m').2 (A.prover s).2⟩⟩)⟩
  · dsimp only; rw [run_old, bind_map_left, show v₀ c ∘ m = v c from funext (a c)]
    exact bind_congr fun l => congrArg pure (propext (b ..).symm)
  · dsimp only; rw [submissions_new, bind_map_left, show v c ∘ m' = v₀ c from funext (a' c)]
    exact bind_congr fun l => congrArg pure (propext (b' ..).symm)
theorem lists_iff {C M M₀ Y : Type} {tC tP k} {ε : ℝ≥0∞} (m : M → M₀) (m' : M₀ → M) {v : C → M → DeterministicAlgorithm Y} {v₀ : C → M₀ → DeterministicAlgorithm Y}
    {W : C → Trace → List (M × Y) → Prop} {W₀ : C → Trace → List (M₀ × Y) → Prop} (back : ∀ x, m (m' x) = x) (a : ∀ c x, v₀ c (m x) = v c x)
    (b : ∀ c tr l, W₀ c tr (l.map (Prod.map m id)) ↔ W c tr l) :
    (∀ A : StatefulAdversary Unit C tC (BoundedAdaptive tP k M₀ Y), Prob (do
        let ((c, state), tr) ← (A.committer ()).val.withTrace
        let l ← (A.prover state).val.run (v₀ c)
        pure (W₀ c tr l)) {won | won} ≤ ε) ↔
      ∀ A : Surface.StatefulAdversary Unit C tC (Surface.BoundedAdaptive tP k M Y), Prob (do
        let ((c, state), tr) ← (A.firstStage ()).val.withTrace
        let l ← (A.secondStage state).val.submissions (v c)
        pure (W c tr l)) {won | won} ≤ ε :=
  lists_iff' m m' a (fun c x => by rw [← a, back]) b fun c tr l => by
    rw [← b, List.map_map, show Prod.map m id ∘ Prod.map m' id = id from funext fun x => Prod.ext (back _) rfl, List.map_id]
theorem splits_iff : Stated.verificationSplitsInTwoChecks ↔ Surface.New.verificationSplitsInTwoChecks := by
  refine ⟨fun k Q => ?_, fun k P h C C' r p key π o o' => ?_⟩
  · obtain ⟨P, rfl⟩ := slim_onto Q
    intro h C C' r π s o
    have := k P h C C' r π.layout π.key (π.shared.old C' s) o s
    simp only [Check.Passes, full_eq, bits_eq, without_eq C C' _ C' s]; exact this.trans (and_congr_right' (and_iff_right rfl))
  · refine passes_new.trans ?_
    by_cases e : π.safeguardCommitment = C'
    · subst e
      have := k P.slim h C π.safeguardCommitment r ⟨p, key, π.new⟩ π.slotString o
      simp only [Check.Passes, bits_eq, without_eq C _ _ π.safeguardCommitment o'] at this
      exact (and_iff_right rfl).trans (this.trans (and_congr_right' (and_iff_right rfl).symm))
    · exact iff_of_false (fun k => e k.1) fun k => e k.2.1
attribute [local irreducible] Prob in
theorem beside_iff : Stated.publishedKnowledgeSoundBesideBitsCheck ↔ Surface.New.publishedKnowledgeSoundBesideBitsCheck :=
  split_iff fun files X => forall₄_congr fun l tC tP k => lists_iff (C := Commitment × (Fin l → Commitment)) oldSubmission newSubmission
    (v := fun c => (publishedProtocols files).new.respondWithBits c.1) (v₀ := fun c => (publishedProtocols files).respondWithBits c.1)
    (W := fun c tr rs => ∃ s b', (s, (true, b')) ∈ rs ∧ ¬ (publishedProtocols files).new.ExtractionSucceeds X.new c.1 c.2 tr s)
    (W₀ := fun c tr rs => ∃ s b', (s, (true, b')) ∈ rs ∧ ¬ (publishedProtocols files).ExtractionSucceeds X c.1 c.2 tr s)
    old_newSubmission (fun _ => withBits_eq _) fun _ _ _ =>
      ⟨fun ⟨_, b', m, u⟩ => by obtain ⟨⟨s, _⟩, m, ⟨⟩⟩ := List.mem_map.1 m; exact ⟨s, b', m, mt (succeeds_iff s).2 u⟩,
        fun ⟨s, b', m, u⟩ => ⟨_, b', List.mem_map_of_mem (f := Prod.map oldSubmission id) m, mt (succeeds_iff s).1 u⟩⟩
section
variable {claim : ProtocolClaim} {P : ExplicitProtocol claim} {s : KL.Dsl.Spec}
attribute [local irreducible] Prob in
theorem digest_at (e : s = claim.spec) {E : Commitment → Trace → Option KL.Eval.LanguageModel} {E' : Commitment → Trace → Option KL.Eval.ConstraintSet} {tC tP k ε} :
    (∀ A : StatefulAdversary Unit (Commitment × Commitment) tC (BoundedAdaptive tP k P.iop.DigestSubmission Bool), Prob (do
        let ((c, state), tr) ← (A.committer ()).val.withTrace
        let l ← (A.prover state).val.run (P.iop.respondByDigest c.1 c.2)
        pure (∃ digest π r π' x, P.iop.Allows π.layout (r.score :: r.prompt) ∧ ((π, digest, .inl r), true) ∈ l ∧ ((π', digest, .inr x), true) ∈ l ∧
          x.slot = slotNumber π.strings.slotString ∧ ¬ ∃ w g, P.model w ∈ E c.1 tr ∧ P.constraints g ∈ E' c.2 tr ∧ P.IsValid (w, g) { r with bits := x.bits })) {won | won} ≤ ε) ↔
      ∀ A : Surface.StatefulAdversary Unit (Commitment × Commitment) tC (Surface.BoundedAdaptive tP k (Digested P.iop.slim) Bool), Prob (do
        let ((c, state), tr) ← (A.firstStage ()).val.withTrace
        let l ← (A.secondStage state).val.submissions (P.iop.slim.respondByDigest c.1 c.2)
        pure (∃ digest π D r s π' x, P.iop.slim.Allows π.layout (r.score :: r.prompt) ∧ ((π, digest, .inl (D, r, s)), true) ∈ l ∧ ((π', digest, .inr x), true) ∈ l ∧
          x.slot = slotNumber s ∧ ¬ ∃ w g, P.model w ∈ E c.1 tr ∧ P.constraints g ∈ E' c.2 tr ∧ P.slim.IsValid (w, g) { r with bits := x.bits })) {won | won} ≤ ε := by
  subst e
  refine lists_iff' (C := Commitment × Commitment) (M := Digested P.iop.slim) (M₀ := P.iop.DigestSubmission) oldDigested newDigested
    (v := fun c => P.iop.slim.respondByDigest c.1 c.2) (v₀ := fun c => P.iop.respondByDigest c.1 c.2)
    (W := fun c tr l => ∃ digest π D r s π' x, P.iop.slim.Allows π.layout (r.score :: r.prompt) ∧ ((π, digest, .inl (D, r, s)), true) ∈ l ∧ ((π', digest, .inr x), true) ∈ l ∧
          x.slot = slotNumber s ∧ ¬ ∃ w g, P.model w ∈ E c.1 tr ∧ P.constraints g ∈ E' c.2 tr ∧ P.slim.IsValid (w, g) { r with bits := x.bits })
    (W₀ := fun c tr l => ∃ digest π r π' x, P.iop.Allows π.layout (r.score :: r.prompt) ∧ ((π, digest, .inl r), true) ∈ l ∧ ((π', digest, .inr x), true) ∈ l ∧
          x.slot = slotNumber π.strings.slotString ∧ ¬ ∃ w g, P.model w ∈ E c.1 tr ∧ P.constraints g ∈ E' c.2 tr ∧ P.IsValid (w, g) { r with bits := x.bits })
    (fun _ => byDigest_old _ _) (fun _ => byDigest_new _ _) (fun _ _ l => ⟨?_, ?_⟩) fun _ _ l => ⟨?_, ?_⟩
  · rintro ⟨d, _, r, _, x, a, m, m', u⟩
    obtain ⟨⟨⟨π, _, ⟨D, _, s⟩ | _⟩, _⟩, m, ⟨⟩⟩ := List.mem_map.1 m
    obtain ⟨⟨⟨π', _, ⟨_, _, _⟩ | _⟩, _⟩, m', ⟨⟩⟩ := List.mem_map.1 m'
    exact ⟨_, π, D, _, s, π', _, a, m, m', u⟩
  · exact fun ⟨d, π, D, r, s, π', x, a, m, m', u⟩ => ⟨d, _, r, _, x, a, List.mem_map_of_mem (f := Prod.map oldDigested id) m, List.mem_map_of_mem (f := Prod.map oldDigested id) m', u⟩
  · rintro ⟨d, _, _, r, _, _, x, a, m, m', u⟩
    obtain ⟨⟨⟨π, _, _ | _⟩, _⟩, m, ⟨⟩⟩ := List.mem_map.1 m
    obtain ⟨⟨⟨π', _, _ | _⟩, _⟩, m', ⟨⟩⟩ := List.mem_map.1 m'
    exact ⟨_, π, _, π', _, a, m, m', u⟩
  · exact fun ⟨d, π, r, π', x, a, m, m', u⟩ => ⟨d, _, _, r, _, _, x, a, List.mem_map_of_mem (f := Prod.map newDigested id) m, List.mem_map_of_mem (f := Prod.map newDigested id) m', u⟩
end
attribute [local irreducible] Prob publishedProtocols in
theorem digests_iff : Stated.publishedChecksCombineByBatchDigest ↔ Surface.New.publishedChecksCombineByBatchDigest :=
  split_iff fun _ _ => forall_old.trans (forall_congr' fun n => forall₃_congr fun _ _ _ => digest_at n.spec_eq)
theorem without_bound {t} : (∀ C C' x π, (P.checkWithoutMessages C C' x π).run.toRandomized.QueryBound t) ↔ ∀ C C' x π, (P.slim.checkWithoutMessages C C' x π).run.toRandomized.QueryBound t := by
  exact ⟨fun k C C' x π => without_eq C C' x 0 [] π ▸ k .., fun k C C' x (p, key, π) => by have := k C C' x ⟨p, key, π.new⟩; rwa [without_eq C C' x π.safeguardCommitment π.slotString] at this⟩
theorem prob_runs {a b : RandomizedAlgorithm Prop} {U} (e : ∀ h, a.run h = b.run h) : Prob a U = Prob b U := MeasureTheory.lintegral_congr fun h => by rw [e]
theorem opens_iff {Secret} (S : Encoding Secret) (o d key C x ρ h) : ((S.scheme o d).opens key (C, []) x ρ).evaluate h = true ↔
    (DeterministicAlgorithm.underOverride workFallback do S.commit o (← d) x ρ).evaluate h = C := by
  simp only [Encoding.scheme, decides, evaluate_workRuled, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, OptionT.run_bind, Option.elimM,
    OptionT.run_monadLift, monadLift_self, map_eq_pure_bind, Option.elim_some]
  unfold guard; split <;> simp [*]
theorem matrices_iff {Secret V : Type} {S : Encoding Secret} {size} (r : Surface.Role) {v : Secret → V} {E ε} : P.MatricesKnowledgeSound S size r.flag v E ε ↔ P.slim.IsKnowledgeSoundOnMatrices (S.as r) size v E ε := by
  unfold Surface.HolographicIOP.IsKnowledgeSoundOnMatrices Surface.HolographicIOP.commit
  rw [accepts_as, show ((S.as r).ofMatrices size).commit = (S.ofMatrices size).commit r.flag from commit_as (S := S.ofMatrices size)]
  generalize r.flag = o
  have same {K St : Type} {t} (a : RandomizedAlgorithm ((K × Commitment × St) × Trace)) (q : St → Bounded t ((IndexKey × Bytes) × (ℕ → ℕ → Scalar) × Salts)) :
      Prob (a >>= fun x => do
        let (sent, M, salts) ← (q x.1.2.2).val
        let accepted ← (S.passes o P.drawString x.1.2.1 sent).toRandomized
        let recomputed ← withWorkFallback do (S.ofMatrices size).commit o (← P.drawString) M ((), salts)
        pure (accepted = true ∧ recomputed = x.1.2.1 ∧ ¬ ∃ secret ρ, v secret ∈ E x.1.2.1 x.2 ∧ ∀ string, S.HasMatrix size secret ρ M string)) {won | won} =
      Prob (a >>= fun x => do
        let (sent, M, salts) ← (q x.1.2.2).val
        let accepted ← (S.passesOnMatrix size o P.drawString x.1.2.1 (sent, M, salts)).toRandomized
        pure (accepted = true ∧ ¬ ∃ secret ρ, v secret ∈ E x.1.2.1 x.2 ∧ ∀ string, S.HasMatrix size secret ρ M string)) {won | won} := prob_runs fun h => by
    simp only [RandomizedAlgorithm.run_bind]
    refine congrArg _ (funext fun x => congrArg _ (funext fun ((key, str), M, salts) => ?_))
    simp only [RandomizedAlgorithm.run_bind, withWorkFallback, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, Encoding.passesOnMatrix, DeterministicAlgorithm.evaluate_bind,
      DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, opens_iff, and_assoc]
  exact forall₂_congr fun _ _ => ⟨fun h a => ((same _ a.secondStage).trans (game_old new_old generateKeys_eq fun _ (_, _) _ => rfl)).trans_le (h ⟨_, a.firstStage ∘ _, a.secondStage⟩),
    fun h a => ((game_new generateKeys_eq fun _ (_, _) _ => rfl).trans (same _ a.prover).symm).trans_le (h ⟨_, a.committer ∘ _, a.prover⟩)⟩
attribute [local irreducible] publishedProtocols in
theorem onMatrices_iff : Stated.publishedCommitProofsAreSoundOnMatrices ↔ Surface.New.publishedCommitProofsAreSoundOnMatrices :=
  split_iff fun _ _ => forall_old.trans (forall_congr' fun _ => exists₂_congr fun _ _ => and_congr_right' (and_congr (matrices_iff .weights) (and_congr (matrices_iff .safeguard) .rfl)))
section
variable {claim : ProtocolClaim} {P : ExplicitProtocol claim} {s : KL.Dsl.Spec}
theorem formed_iff {shapes : BatchShapes} : (∀ hash C C' r proof opening, (decides (P.iop.checkAll C C' r proof opening)).evaluate hash = true →
      let B := shapes.shape (P.iop.indexOf proof.layout); r.WellFormed s (B.longestIn B.positions)) ↔
    ∀ hash C C' r proof part, (P.iop.slim.checkAll C C' r proof part).Passes hash →
      let B := shapes.shape (P.iop.slim.indexOf proof.layout); r.WellFormed s (B.longestIn B.positions) := by
  exact ⟨fun k h C C' r π (s, o) u => k h C C' r _ o (full_eq C C' r s o π ▸ u), fun k h C C' r π o u => k h C C' r _ _ (passes_new.1 u).2⟩
end
/-- The game on two requests in one slot. -/
def twice (P : HolographicProtocol) : (Commitment × Commitment) × P.Proof × (Bool → ProofRequest × Bytes × Bytes) → RandomizedAlgorithm Prop
  | ((C, C'), (p, key, strings), sent) => do
    let passes (second : Bool) := let (r, slotString, opening) := sent second
      (decides (P.checkAll C C' r (p, key, { strings with slotString }) opening)).toRandomized
    let slot (second : Bool) := let (_, slotString, _) := sent second; slotNumber slotString
    let rest (second : Bool) := let (r, _) := sent second; ({ r with score := 0 } : ProofRequest)
    pure ((← passes false) ∧ (← passes true) ∧ slot false = slot true ∧ rest false ≠ rest true)
def twice' (P : Surface.HolographicIOP) : (Commitment × Commitment) × P.Proof × (Bool → ProofRequest × Surface.SlotProof) → RandomizedAlgorithm Prop
  | ((C, C'), proof, sent) => do
    let passes (second : Bool) := let (r, part) := sent second
      decides (P.checkAll C C' r proof part)
    let slot (second : Bool) := let (_, slotString, _) := sent second; slotNumber slotString
    let rest (second : Bool) := let (r, _) := sent second; ({ r with score := 0 } : ProofRequest)
    pure ((← passes false) ∧ (← passes true) ∧ slot false = slot true ∧ rest false ≠ rest true)
theorem twice_eq (x) : twice' P.slim x = twice P (x.1, oldProof (x.2.1.old x.1.2), x.2.2) := by
  obtain ⟨⟨C, C'⟩, π, f⟩ := x
  have e r (y : Surface.SlotProof) : P.slim.checkAll C C' r π y = P.checkAll C C' r (oldProof (π.old C' y.1)) y.2 := full_eq ..
  simp only [twice', e]; rfl
theorem mapped_iff {α β : Type} {t ε} (m : α → β) (m' : β → α) (back : ∀ x, m (m' x) = x) {g : α → RandomizedAlgorithm Prop} {g₀} (e : ∀ x, g x = g₀ (m x)) :
    (∀ A : Bounded t β, Prob (A.val >>= g₀) {won | won} ≤ ε) ↔ ∀ A : Bounded t α, Prob (A.val >>= g) {won | won} ≤ ε :=
  ⟨fun h A => le_of_eq_of_le (congrArg (Prob · _) ((bind_congr e).trans (bind_map_left ..).symm)) (h (Proofs.Games2.mapB m A)),
    fun h A => le_of_eq_of_le (congrArg (Prob · _) ((bind_congr fun x => by rw [e, back]).trans (bind_map_left m' A.val g).symm)) (h (Proofs.Games2.mapB m' A))⟩
theorem prob_after {α : Type} (a : RandomizedAlgorithm α) {g g' : α → RandomizedAlgorithm Prop} (le : ∀ h x, ((g x).run h).toOuterMeasure {won | won} ≤ ((g' x).run h).toOuterMeasure {won | won}) :
    Prob (a >>= g) {won | won} ≤ Prob (a >>= g') {won | won} := MeasureTheory.lintegral_mono fun h => by
  simp only [RandomizedAlgorithm.run_bind, PMF.toOuterMeasure_bind_apply]
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (le h x) _
attribute [local irreducible] Prob twice twice' in
theorem twice_new {t ε} (h : ∀ A : Bounded t _, Prob (A.val >>= twice P) {won | won} ≤ ε) (A : Bounded t _) : Prob (A.val >>= twice' P.slim) {won | won} ≤ ε := by
  have := h (Proofs.Games2.mapB (fun x => (x.1, oldProof (x.2.1.old x.1.2), x.2.2)) A)
  rw [Proofs.Games2.mapB, bind_map_left] at this; rwa [funext twice_eq]
theorem twice_iff {t ε} : (∀ A : Bounded t _, Prob (A.val >>= twice P) {won | won} ≤ ε) ↔ ∀ A : Bounded t _, Prob (A.val >>= twice' P.slim) {won | won} ≤ ε := by
  refine ⟨twice_new,
    fun h A => le_trans ?_ (h (Proofs.Games2.mapB (fun x => (x.1, (newProof x.2.1).new, x.2.2)) A))⟩
  refine (prob_after _ fun h ⟨⟨C, C'⟩, ⟨p, key, π⟩, f⟩ => ?_).trans_eq (congrArg (Prob · _) (bind_map_left ..).symm)
  simp only [twice, twice', Surface.lift_eq, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  exact (if_pos ⟨(passes_new.1 won.1).2, (passes_new.1 won.2.1).2, won.2.2⟩).ge
attribute [local irreducible] Prob publishedProtocols in
theorem bind_new (k : Stated.publishedSlotsBindRequests) : Surface.New.publishedSlotsBindRequests := fun files n =>
  let ⟨⟨shapes, a, b⟩, c⟩ := k files n.old
  ⟨⟨shapes, by unfold Surface.publishedProtocols; exact forms_slim _ a, formed_iff.1 (by show ∀ _ _ _ _ _ _, _ → ProofRequest.WellFormed _ n.spec _; exact n.spec_eq ▸ b)⟩, fun t => twice_iff.1 (c t)⟩
attribute [local irreducible] Prob publishedProtocols in
theorem bind_old (k : Surface.New.publishedSlotsBindRequests)
    (blind : ∀ files n, let P := ((publishedProtocols files).protocol n).iop; ∀ p l, P.Admitted p l ↔ P.Admitted p (clients (texts l))) :
    Stated.publishedSlotsBindRequests := fun files => forall_old.2 fun n =>
  let ⟨⟨shapes, a, b⟩, c⟩ := k files n
  ⟨⟨shapes, forms_old _ (blind files _) (by unfold Surface.publishedProtocols at a; exact a), n.spec_eq ▸ formed_iff.2 b⟩, fun t => twice_iff.2 (c t)⟩
/-- A game with a seed between the stages. -/
theorem seeded_iff {C M M₀ Y : Type} {tC tP k n} {ε : ℝ≥0∞} (m : M → M₀) (m' : M₀ → M) {v : C → M → DeterministicAlgorithm Y} {v₀ : C → M₀ → DeterministicAlgorithm Y}
    {W : C → Trace → ℕ → List (M × Y) → Prop} {W₀ : C → Trace → ℕ → List (M₀ × Y) → Prop} (back : ∀ x, m (m' x) = x) (a : ∀ c x, v₀ c (m x) = v c x)
    (b : ∀ c tr z l, W₀ c tr z (l.map (Prod.map m id)) ↔ W c tr z l) :
    (∀ A : StatefulAdversary Unit C tC (ℕ → BoundedAdaptive tP k M₀ Y), Prob (do
        let ((c, state), tr) ← (A.committer ()).val.withTrace
        let draw ← RandomizedAlgorithm.sample n .done
        let l ← (A.prover state draw.val).val.run (v₀ c)
        pure (W₀ c tr draw.val l)) {won | won} ≤ ε) ↔
      ∀ A : Surface.StatefulAdversary Unit C tC (ℕ → Surface.BoundedAdaptive tP k M Y), Prob (do
        let ((c, state), tr) ← (A.firstStage ()).val.withTrace
        let draw ← RandomizedAlgorithm.sample n .done
        let l ← (A.secondStage state draw.val).val.submissions (v c)
        pure (W c tr draw.val l)) {won | won} ≤ ε := by
  refine ⟨fun h A => le_of_eq_of_le (congrArg (Prob · _) (bind_congr fun ((c, st), tr) => bind_congr fun z => ?_)) (h ⟨_, A.firstStage, fun s z => ⟨(A.secondStage s z).1.old m, (bound_old m).2 (A.secondStage s z).2⟩⟩),
    fun h A => le_of_eq_of_le (congrArg (Prob · _) (bind_congr fun ((c, st), tr) => bind_congr fun z => ?_)) (h ⟨_, A.committer, fun s z => ⟨(A.prover s z).1.new m', (bound_new m').2 (A.prover s z).2⟩⟩)⟩
  · dsimp only; rw [run_old, bind_map_left, show v₀ c ∘ m = v c from funext (a c)]
    exact bind_congr fun l => congrArg pure (propext (b ..).symm)
  · dsimp only; rw [submissions_new, bind_map_left, show v c ∘ m' = v₀ c from funext fun x => by rw [Function.comp, ← a, back]]
    refine bind_congr fun l => congrArg pure (propext ?_)
    rw [← b, List.map_map, show Prod.map m id ∘ Prod.map m' id = id from funext fun x => Prod.ext (back _) rfl, List.map_id]
theorem accepted_iff {R T T₀ : Type} (m : T → T₀) {l : List ((R × T) × Bool)} {φ : R → Prop} :
    (∃ r rest, ((r, rest), true) ∈ l.map (Prod.map (Prod.map id m) id) ∧ φ r) ↔ ∃ r rest, ((r, rest), true) ∈ l ∧ φ r :=
  ⟨fun ⟨_, _, a, u⟩ => by obtain ⟨⟨⟨_, _⟩, _⟩, a, ⟨⟩⟩ := List.mem_map.1 a; exact ⟨_, _, a, u⟩, fun ⟨_, _, a, u⟩ => ⟨_, _, List.mem_map_of_mem a, u⟩⟩
attribute [local irreducible] Prob decides HolographicProtocol.checkAll Surface.HolographicIOP.checkAll in
theorem few_at {n tC tP k ε} (φ : Commitment × List ℕ → Trace → ℕ → ProofRequest → Prop) :
    (∀ A : StatefulAdversary Unit (Commitment × List ℕ) tC (ℕ → BoundedAdaptive tP k (ProofRequest × P.Proof × Bytes) Bool), Prob (do
        let ((c, state), tr) ← (A.committer ()).val.withTrace
        let draw ← RandomizedAlgorithm.sample n .done
        let l ← (A.prover state draw.val).val.run fun x => decides (P.checkAll c.1 x.2.1.strings.safeguardCommitment x.1 x.2.1 x.2.2)
        pure (∃ r rest, ((r, rest), true) ∈ l ∧ φ c tr draw.val r)) {won | won} ≤ ε) ↔
      ∀ A : Surface.StatefulAdversary Unit (Commitment × List ℕ) tC (ℕ → Surface.BoundedAdaptive tP k (ProofRequest × Commitment × P.slim.Proof × Surface.SlotProof) Bool), Prob (do
        let ((c, state), tr) ← (A.firstStage ()).val.withTrace
        let draw ← RandomizedAlgorithm.sample n .done
        let l ← (A.secondStage state draw.val).val.submissions fun x => decides (P.slim.checkAll c.1 x.2.1 x.1 x.2.2.1 x.2.2.2)
        pure (∃ r rest, ((r, rest), true) ∈ l ∧ φ c tr draw.val r)) {won | won} ≤ ε :=
  seeded_iff (C := Commitment × List ℕ) (M := ProofRequest × Commitment × P.slim.Proof × Surface.SlotProof) (M₀ := ProofRequest × P.Proof × Bytes) (Prod.map id fun y => (oldProof (y.2.1.old y.1 y.2.2.1), y.2.2.2))
    (Prod.map id fun y => (y.1.strings.safeguardCommitment, (newProof y.1).new, y.1.strings.slotString, y.2))
    (v := fun c x => decides (P.slim.checkAll c.1 x.2.1 x.1 x.2.2.1 x.2.2.2)) (v₀ := fun c x => decides (P.checkAll c.1 x.2.1.strings.safeguardCommitment x.1 x.2.1 x.2.2))
    (W := fun c tr z l => ∃ r rest, ((r, rest), true) ∈ l ∧ φ c tr z r) (W₀ := fun c tr z l => ∃ r rest, ((r, rest), true) ∈ l ∧ φ c tr z r)
    (fun _ => rfl) (fun _ _ => congrArg decides (full_eq ..).symm) fun _ _ _ _ => accepted_iff _
attribute [local irreducible] Prob publishedProtocols KL.Eval.eval closeReplies permissiveShare replyBound in
set_option smartUnfolding false in
theorem outputs_iff : Stated.acceptedOutputsAreOneOfFew ↔ Surface.New.acceptedOutputsAreOneOfFew :=
  split_iff fun files X => forall_old.trans (forall_congr' fun n => forall₂_congr fun L s => by
    rw [← n.spec_eq]
    exact forall₃_congr fun _ _ _ => few_at fun c tr seed request => ∃ r, request.Carries r ∧ (r.prompt = c.2 ∧ r.seed = seed ∧ r.temperature = 256 ∧ r.text.length ≤ L) ∧
      ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧ ¬ ∃ M ∈ X.model n.old c.1 tr, KL.Eval.IsMember n.spec M ∧
        let m := r.reply.length
        let close := closeReplies (KL.Eval.eval n.spec M) (KL.Eval.noiseNumber seed) c.2 m a
        r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a)
open Proofs.Games Proofs.Steps Proofs.Core.At Proofs.Extra.Sharp Proofs.Games2 in
theorem stages : Surface.New.commitmentsAnnouncedInStages := by
  intro K Mo Co Output index i small E E' δ ε check Wrong both W stable rarely n adversary
  let late (c : W × W × Output) : (W × W) × Output := ((c.1, c.2.1), c.2.2)
  let other : Surface.StatefulAdversary K (W × W) n (Bounded 0 Output) := ⟨Output, fun keys => mapB late (adversary keys), fun x => ⟨pure x, trivial⟩⟩
  let c := Surface.afterIndexer index adversary
  have e' : Surface.afterIndexer index other.firstStage = Prod.map id late <$> c := Bridge.after_map ..
  have bound : c.QueryBound (i + (n + 0)) := bound_bind small fun keys => bound_bind (adversary keys).2 fun _ => trivial
  refine le_trans (prob_le_add fun h => ?_) (add_le_add (rarely n 0 other) (stable_iff.1 stable _ ((fun _ => ()) <$> c) ((queryBound_map ..).2 bound)))
  erw [e']
  simp only [RandomizedAlgorithm.run_bind, logged_map, PMF.bind_map]
  refine bind_le_add _ fun ⟨⟨keys, ⟨C, _⟩, ⟨C', _⟩, a⟩, Q₁⟩ => ?_
  simp only [late, other, Surface.lift_eq, Prod.map, id, Function.comp, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  by_cases wrong : Wrong (E C Q₁) (E' C' Q₁) a
  · exact le_add_right (if_pos ⟨won.1, wrong⟩).ge
  refine le_add_left (if_pos (by_contra fun k => won.2 ⟨_, _, fun Q a => congrArg Prod.fst (by_contra fun e : ¬ (E C Q, E' C Q) = _ => k ⟨_, _, a.1, a.2, e⟩),
    fun Q a => congrArg Prod.snd (by_contra fun e : ¬ (E C' Q, E' C' Q) = _ => k ⟨_, _, a.1, a.2, e⟩), wrong⟩)).ge
attribute [local irreducible] Prob in
theorem stages_old (k : Surface.New.commitmentsAnnouncedInStages) : Stated.commitmentsAnnouncedInStages := by
  intro claim P i small E E' δ ε Output check Wrong both W stable rarely n adversary
  refine (game_new generateKeys_eq fun _ ((_, _), (_, _), _) _ => rfl).trans_le
    (k P.iop.slim.generateKeys i ((index_bound generateKeys_eq).1 small) E E' δ ε (check ∘ oldKeys) Wrong stable (fun tC tP a => ?_) n (adversary ∘ oldKeys))
  exact (game_old new_old generateKeys_eq fun _ (((_, _), (_, _)), _) _ => rfl).trans_le (rarely tC tP ⟨_, a.firstStage ∘ _, a.secondStage⟩)
end Statements.Bridge.Slots
