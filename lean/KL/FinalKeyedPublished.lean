-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedPublished.lean: the statements of KL/Published on the honest side, for the prover and verifier under a key. -/
import KL.FinalKeyedDrawn
import KL.FinalKeyedMore
import KL.PasteToll
import KL.FinalOwnPublished
noncomputable section
namespace KL.Final.Provider
open KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
variable {setup : Setup} (places : setup.Places) (provider : Provider setup) (routines : provider.Routines)
/-- What a refused request gets. -/
def noProof : setup.KeyedProof := ((places, someTag), [], CodeToy.Argument.noFiles, none, none)
end KL.Final.Provider
namespace KL.Published
open KL.Klv KL.Final FlashProve0160 FlashProve0160.Bridge FlashProve0160.AtEveryRequest
open scoped ENNReal Classical
variable {setup : Final.Setup} (scoreClass : ℕ) (head : List Token)
variable (setup) in
/-- As ourBudget, with index and openings: under 2^53, or 2^56. -/
def keyedBudget : ℕ := 12 * 2 ^ 48 + 16 * tier setup.schedules.pair
namespace Proof
section
open FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
variable {I X Y PP IVK K K' Pf : Type} {A : Argument 256 I X Y IVK K Pf} {B : Argument 256 I X Y IVK K' Pf} {R : IndexedRelation I X Y PP} (f : VerifiableInference.Hash → K' → K)
  (c : ∀ i h, (A.C i).run h = ((B.C i).run h).map (Prod.map id (f h))) (q : ∀ i h, ∀ key ∈ ((B.C i).run h).support, ∀ x w, R.rel i x w → (B.P key.2 x w).run h = (A.P (f h key.2) x w).run h)
include c q in
/-- A prover that makes a part of its key anew is as private. -/
theorem rekeyed {S ζ} (k : HasStrongIndexPrivacyWith R A S ζ) : HasStrongIndexPrivacyWith R B S ζ := fun i Z valid => by
  have loop h key (e : ∀ x w, R.rel i x w → (B.P key x w).run h = (A.P (f h key) x w).run h) (U : AdvVerifier 256 X Pf) : ∀ n v, (realLoop B Z key U n v).run h = (realLoop A Z (f h key) U n v).run h := by
    induction U with
    | halt => exact fun _ _ => rfl
    | query _ _ ih => exact fun _ _ => ih ..
    | sample _ _ ih => exact fun _ _ => congrArg (PMF.bind _) (funext fun _ => ih ..)
    | request _ ih =>
      rintro (_ | n) v; · rfl
      rw [realLoop, realLoop]; cases z : Z v with
      | none => rfl
      | some x => simp only [CommitAndProve.run_bind, ih, e _ _ (valid _ _ _ z)]
  have e V N E : CommitAndProve.Pr (realExp B V Z i N) E = CommitAndProve.Pr (realExp A V Z i N) E := MeasureTheory.lintegral_congr fun h => congrArg (prob · _) <| by
    simp only [realExp, bind_eq, CommitAndProve.run_bind, c, PMF.bind_map]
    exact ProofService.bind_congr_support _ fun key u => loop h _ (q i h key u) ..
  have := k i Z valid
  unfold PrivacyFor at this ⊢; simp only [e]; exact this
theorem run_commit (A : VerifiableInference.ArgumentSystem) (w h) : (A.asArgument.C w).run h = (A.sampleCommitmentRandomness.run h).map fun r => ((A.commit w r).evaluate h, w, r) := by
  simp only [ArgumentSystem.asArgument, RandomizedOracleAlgorithm.run_toCommitAndProve, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind]; rfl
theorem run_prove (A : VerifiableInference.ArgumentSystem) (w r x h) : (A.asArgument.P (w, r) x ()).run h = (A.prove w r x.1 x.2).run h := RandomizedOracleAlgorithm.run_toCommitAndProve ..
theorem sound_read {A : VerifiableInference.ArgumentSystem} {e claim ε Q Z} (k : SoundForWith A e claim ε) (told sample commit prove) :
    SoundForWith { A with PublicParameters := Q, publicParameters := told, CommitmentRandomness := Z, sampleCommitmentRandomness := sample, commit, prove } e claim ε := k
theorem binds_read {A : VerifiableInference.ArgumentSystem} {e ε Q Z} (g : Z → A.CommitmentRandomness) (k : BindsWith A e ε) (told sample prove) :
    BindsWith { A with PublicParameters := Q, publicParameters := told, CommitmentRandomness := Z, sampleCommitmentRandomness := sample, commit w r := A.commit w (g r), prove } e ε := fun x y σ c u opener v => by
  refine le_of_eq_of_le (MeasureTheory.lintegral_congr fun h => congrArg (VerifiableInference.eventProbability · _) ?_) (k x y σ c u (fun s => (opener s).bind fun z => .done (z.1, g z.2)) fun s => ManyProofsKit.qb_bind (n := 0) (v s) fun _ => by exact trivial)
  simp only [bind, ManyProofsKit.run_bind, ManyProofsKit.run_done, PMF.bind_bind, PMF.pure_bind]
variable {setup : Final.Setup} (formed : setup.Formed) (provider : Provider setup) (routines : provider.Routines)
include formed
omit formed in
open Credit Guarded in
theorem provesFewer {p} [Big p] {S : Spun p} {H W} (first trees) (yes : S.passes) (x r) : let P := S.dressed H W first trees
    (Paid (P.release first x r) 0 Any ∧ FewAlg (P.release first x r) S.toPair.sizes.start Any) ∧ (∀ m, (P.seededTape m).QueryBound 0) ∧
    ∀ m tape texts names, Paid (P.prove m x r tape texts names) 0 Any ∧ FewAlg (P.prove m x r tape texts names) S.toPair.batchEffort Any := by
  intro P
  have e : S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 := rfl
  have o m : Orderly (P.committers m x r).model ∧ ∀ part k, Orderly ((P.committers m x r).safeguard part k) := by
    refine ⟨⟨nofun, nofun, fun s _ point b => Even.salted (s := .answer _ _ _ _) (follows_even (System.once_follows _ _ _ (sides yes).1 ..) ..) _⟩, ?_⟩
    rintro _ ⟨⟩
    exact ⟨nofun, nofun, fun s _ point b => Even.salted (s := .answer _ _ _ _) (follows_even (System.once_follows (S.at s).safe _ _ (sides yes).2 ..) ..) _⟩
  exact ⟨⟨seq (both (o _).1 (o _).2) fun _ _ => trivial, Counted.step (Spun.few_start first trees yes first x r) (fun _ _ => Counted.done trivial) le_rfl⟩, fun _ => withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _, fun m tape texts _ =>
    ⟨prove (o _).1 (o _).2 (fun s d d' b => (follows_even ((S.at s).both_follows H (W.at s x) yes m (W.load s x) r.1 tape.1 texts d.1 d'.1 b) ..).salted _) _,
      few_le (Spun.few_proving (Spun.few_start first trees yes m x r) (of_decide_eq_true yes).2.1 rfl rfl (S.few_string yes) (Spun.few_batch first trees yes m x r tape _ _)) (show _ + 37 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)⟩⟩
end
end Proof
end KL.Published
