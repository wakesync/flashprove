-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSetup.lean: the error of the setup stands apart from that of a proof.
The matrices are hashed from a closed list of names, so one event serves all setups, whoever picks them and whenever. Under a root it is counted twice a site, once more if the root is published, and once for each kit's verdicts; that once would do isn't proved. -/
import KL.SetupError
import KL.FinalRequest
import KL.KeyedGRootScheme
namespace KL.Final
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
/-- **The error of proofs**: a lucky round, each check with its seal, collisions among so many more hashes, the rule that ends a search for work. -/
noncomputable def proofError (queries checks hashes : ℕ) : ℝ≥0∞ := queries / 2 ^ 128 + 47 * checks / 2 ^ 125 + 2 * collisionError (queries + hashes) + 1 / 2 ^ 250
/-- **The errors of KL/FinalTop, in two parts.** -/
theorem errorsApart (queries checks : ℕ) : keyedErrorForMany queries checks = proofError queries checks (checks * 2 ^ 49) + setupError ∧
    keyedError queries = proofError queries 1 (2 ^ 49) + setupError ∧ indexedError queries = proofError queries 1 (2 ^ 55) + setupError ∧
    Keyed.UnderRoot.Pinned.rootError queries = 2 * (proofError (queries + 1) 1 (2 ^ 55) + collisionError (queries + 2 ^ 55)) + 2 * setupError := by
  have one (q) : indexedError q = proofError q 1 (2 ^ 55) + setupError := by rw [proofError, Nat.cast_one, mul_one]; rfl
  refine ⟨rfl, by rw [← one_mul (2 ^ 49)]; rfl, one _, ?_⟩
  rw [Keyed.UnderRoot.Pinned.rootError, one]; ring
/-- Up to 2^62 queries a proof errs by 2^-128 a query and 2^-119.43. -/
theorem proofError_le {queries hashes : ℕ} (few : queries ≤ 2 ^ 62 ∧ hashes ≤ 2 ^ 55) : proofError queries 1 hashes ≤ queries / 2 ^ 128 + 189 / 2 ^ 127 := by
  have : collisionError (queries + hashes) ≤ collisionError (2 ^ 62 + 2 ^ 55) := by unfold collisionError; gcongr <;> omega
  rw [proofError, add_assoc, add_assoc]; grw [this]; gcongr _ + ?_
  rw [collisionError, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; norm_num
/-- Soundness for many proofs, where the public strings have the known values. They are free to all, and the extractors read the other queries. -/
def SoundAtStrings {Weights Safeguard : Type} (known : Published) (V : OnRequest.Verifier) (extractor : Commitment → QueryLog → Option Weights) (extractor' : Commitment → QueryLog → Option Safeguard)
    (Holds : V.Key → Weights → Safeguard → OnRequest.Request → Prop) (variants : List Token → List (List Token)) (ε : (queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries proofs : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm ((Commitment × Commitment) × State)), committer.QueryBound committerQueries →
    ∀ provider : State → V.Provider, (∀ state, (provider state).Bound proverQueries proofs) →
      ∫⁻ hash, eventProbability (RandomizedOracleAlgorithm.run (hashWithValues known hash) do
          let ((told, state), queryLog) ← committer.withQueryLog
          let log : V.Log ← (provider state).interact (V.answer variants told)
          let other := withoutValues known queryLog
          pure (¬OnRequest.Verifier.AllHold Holds (extractor told.1 other) (extractor' told.2 other) log.Accepts)) {won | won} ∂uniformRandomOracle ≤ ε (committerQueries + proverQueries) proofs
attribute [local irreducible] PublicFiles.outer Rooms.outer
open ManyProofsKit OnRequest in
theorem Proof.atStrings {W S V} {B : BitCheck} (F : OnRequest.Follows V (B.underRule endRule)) {variants} {e : _ → _ → Option W} {e' : _ → _ → Option S} {Right} (g : Hash)
    (k : VerdictsSoundAdaptiveAtEach (B.withValues (KL.shown g)) variants e e' Right (Keyed.Proof.errorAt perCheck)) :
    SoundAtStrings (KL.shown g) V e e' (F.Holds Right) variants fun queries checks => proofError queries checks (checks * 2 ^ 49) := fun a b n St c d p q => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) ((KL.verdictsAtString (A := B) g (fun _ => ⟨fun _ _ _ _ => (Compiler.Proof.evaluate_withValues ..).symm, fun _ _ _ => (Compiler.Proof.evaluate_withValues ..).symm⟩)
    k a b n St c d (fun s => (p s).map F.sent F.seen) fun s => (q s).map _ _).trans ?_)
  · simp only [bind, pure]; rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine ManyProofsKit.ep_bind_le fun x => ?_
    rw [ep_map, ep_map]; exact F.interact _ _ _ fun l l' => F.wrong
  · exact (ENNReal.add_le_add_iff_right (a := setupError) (by unfold setupError; finiteness)).1 (((add_right_comm ..).trans_le Keyed.Proof.wider).trans_eq (errorsApart _ n).1)
/-- **Paid once.** But for setupError the public strings are good. At good strings every setup and every set of rooms is sound for many requests, reply and bits, at the error of proofs alone. Kits and roots aren't stated. -/
theorem setupErrorIsPaidOnce : uniformRandomOracle {strings | ¬ Listed.Good strings} ≤ setupError ∧ ∀ strings, Listed.Good strings → ∀ variants : List Token → List (List Token), (∀ prompt, (variants prompt).length ≤ 42) →
    let ε (queries checks : ℕ) := proofError queries checks (checks * 2 ^ 49)
    (∀ setup : Setup, setup.FormedOnce → SoundAtStrings (KL.shown strings) setup.requestVerifier setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) variants ε) ∧
    ∀ {kinds} (rooms : Rooms kinds), rooms.FormedOnce → SoundAtStrings (KL.shown strings) rooms.requestVerifier rooms.extractor rooms.safeguardExtractor rooms.Holds variants ε :=
  ⟨Listed.rare, fun g good _ few => ⟨fun s formed => OnRequests.Proof.holds_eq _ ▸ Proof.atStrings (B := s.outer.bitCheckSome false) s.follows g (OnRequests.Proof.atString few s formed good),
    fun rooms formed => OnRequests.Proof.holds_eqIn _ ▸ Proof.atStrings (B := rooms.outer.bitCheckSome false) rooms.follows g (OnRequests.Proof.roomsAtString few rooms formed good)⟩⟩
end KL.Final
