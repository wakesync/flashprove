-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequestMore.lean: kits that klv didn't keep, brought files at the program's bytes, and small facts on the verifier of requests. -/
import KL.FinalRequestAny
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference OnRequest
open scoped ENNReal Classical
def OnRequest.Follows.among {ι : Type} {V : ι → Verifier} {B : ι → BitCheck} (F : ∀ i, OnRequest.Follows (V i) (B i)) (any : ∀ i, (B i).Evidence) : OnRequest.Follows (Verifier.among V) (Among.bitCheck B) where
  files π := (⟨π.1, ((F _).files π.2).1⟩, Function.update any π.1 ((F _).files π.2).2)
  allows k := (F _).allows k.2
  want k b := ⟨k.1, (F _).want k.2 b⟩
  same h c r π := by
    refine ((F _).same ..).trans (and_congr_right' (and_congr_right' (.symm ((iff_of_eq (congrArg (· = _) (congrFun (evaluate_bind ..) _))).trans ?_))))
    simp only [Function.update_self]
    exact (Option.map_injective (f := Sigma.mk (β := fun i => (B i).Reading) π.1) fun _ _ e => eq_of_heq (Sigma.mk.inj e).2).eq_iff (b := some _)
namespace Final
open KL.Klv KL.Main KL.Bridge
/-- **One proof, for kits that klv didn't keep**, at the sum of the kits' errors. -/
theorem Sets.OnRequests.soundness_atTheSum {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (formed : ∀ kit, (sets kit).FormedOnce) (one : OneFrame sets) :
    (requestVerifier sets).Sound (extractor sets) (safeguardExtractor sets) (Holds sets) ((last + 1) * keyedError ·) := by
  rw [show (fun q => (last + 1) * keyedError q) = fun q => ∑ _ : Fin (last + 1), keyedError q from funext fun _ => by simp]
  refine ((OnRequest.Follows.among (fun kit => (sets kit).follows) fun _ => []).one (Among.verdicts (A := fun j => (sets j).onceBitCheckSome) (e' := extractor sets) (f' := safeguardExtractor sets)
    (Right' := fun w g p o r => ValidAs sets r.1 w p o ∧ ∃ s ∈ g r.1, Final.OnRequests.Proof.BothIn (sets r.1) (w.1 r.1) s p o r.2) (fun kit => (Keyed.Proof.someProof (sets := sets) kit).some) (fun _ _ _ _ _ s _ _ _ m u r => ?_)
    fun j => Final.Proof.oneReading (Final.OnRequests.Proof.manyRooms (by simp) (sets j) (formed j)))).imp fun _ _ _ _ ⟨a, b, s, c, d⟩ => ⟨b, s, c, a, d⟩
  obtain ⟨all, m', rfl⟩ := Sets.Proof.lifts one m; exact ⟨all, m', _, rfl, Sets.Proof.validAs one rfl r.1, s, u, r⟩
theorem OnRequests.Proof.cast {A B : PublicFiles} (z : A = B) (c r) (π : B.KeyedProof) (y) : A.requestVerifier.verify c r (z ▸ π, y) = B.requestVerifier.verify c r (π, y) := by cases z; rfl
/-- With its own bytes a setup that klv reads and seals is among the files that may be brought, and under BLAKE2b the check is the Lean verifier's. -/
theorem OnRequests.anyFiles_atTheProgram (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) (formed : setup.FormedOnce ∧ setup.Unlisted) :
    ∃ (picked : Once.Brings) (own : picked.1.files = setup.toPublicFiles), picked.1.statement = statement ∧ (picked.1.setup = setup ∧ picked.1.texts = texts) ∧ ∀ told request proof opening,
      (verifierOfAnyFiles.verify told request ⟨picked, own ▸ proof, opening⟩).evaluate blake2b = verifies setup told request proof opening := by
  obtain ⟨x, own, a, b, tied⟩ := Once.anyFiles_atTheProgram _ read formed
  refine ⟨x, own, a, b, fun c r π y => ?_⟩
  simp only [evaluate_bind, evaluate_pure, tied, Bool.true_and]; exact congrArg (DeterministicOracleAlgorithm.evaluate blake2b) (Proof.cast own ..)
theorem Sets.OnRequests.broughtFiles_atTheProgram {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (kit room) {pin texts statement tokens} (read : ((sets kit).setup room).Read pin texts statement tokens)
    (formed : ((sets kit).setup room).FormedOnce ∧ ((sets kit).setup room).Unlisted) : ∃ (brought : Once.Brings sets) (own : brought.1.files = ((sets kit).setup room).toPublicFiles), brought.1.kit = kit ∧ ∀ told request proof opening,
      ((verifierOfBrought sets).verify told request ⟨brought, own ▸ proof, opening⟩).evaluate blake2b = verifies ((sets kit).setup room) (told.1, told.2 kit) request proof opening := by
  obtain ⟨x, own, -, ⟨e, -⟩, tied⟩ := Final.Once.anyFiles_atTheProgram _ read formed
  refine ⟨⟨⟨x.1, kit, room, e⟩, x.2⟩, own, rfl, fun c r π y => ?_⟩
  simp only [evaluate_bind, evaluate_pure, tied, Bool.true_and]; exact congrArg (DeterministicOracleAlgorithm.evaluate blake2b) (Final.OnRequests.Proof.cast own ..)
theorem Keys.OnRequests.broughtFiles_atTheProgram {Name : Type} (keys : Keys Name) (key) {pin texts statement tokens} (read : (keys.setup key).Read pin texts statement tokens) (formed : (keys.setup key).FormedOnce ∧ (keys.setup key).Unlisted) :
    ∃ (brought : Once.Brings keys) (own : brought.1.files = (keys.setup key).toPublicFiles), brought.1.key = key ∧ ∀ told request proof opening,
      ((verifierOfBrought keys).verify told request ⟨brought, own ▸ proof, opening⟩).evaluate blake2b = verifies (keys.setup key) told request proof opening := by
  obtain ⟨x, own, -, ⟨e, -⟩, tied⟩ := Final.Once.anyFiles_atTheProgram _ read formed
  refine ⟨⟨⟨x.1, key, e⟩, x.2⟩, own, rfl, fun c r π y => ?_⟩
  simp only [evaluate_bind, evaluate_pure, tied, Bool.true_and]; exact congrArg (DeterministicOracleAlgorithm.evaluate blake2b) (Final.OnRequests.Proof.cast own ..)
/-- Another text with the same settings leaves the verifier of requests as it is. -/
theorem PublicFiles.otherNames_onRequests (files : Files) (settings : Says.Further) (text text' shared) : let a : PublicFiles := ⟨files, some (settings, text), shared⟩; let b : PublicFiles := ⟨files, some (settings, text'), shared⟩
    b.requestVerifier = a.requestVerifier ∧ (b.FormedOnce ↔ a.FormedOnce) := ⟨rfl, .rfl⟩
/-- Both commitments of a judge bind. No verifier is named, so this holds under seals too. -/
theorem Judge.commitmentsBind (judge : Judge) : Binds judge.commit judge.extractor soundnessError ∧ Binds judge.commitSafeguard judge.safeguardExtractor soundnessError := judge.verdictSoundness.2
end Final
end KL
