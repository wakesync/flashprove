-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKitsAny.lean: what the argument with links by kit keeps under any provider and simulator: openings, binding, keys and verifier. -/
import KL.KeyedGKitsSecure
noncomputable section
namespace KL.Keyed.Kits.Outers.ByKit
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Kits.Outers.Proof
variable {K : Kits} {Y : K.Outers} {P P' : Y.Made → K.Provider} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)}
theorem opening (opened : ∀ x, Opens (P x)) (w s) : CommitAndProve.Pr (openExp (linked Y P key index) w s) (fun _ => {some false}) ≤ 0 := by
  refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (Kits.Proof.Serving.opening (key := Y.seals.names key) (provider := Y.serving P) (fun w s r h => opened r.1 w s r.2 h) w s)
  rw [Once.Proof.open_run (keys := allKeys Y P key index ((Once.both index Y.make).evaluate (endRule.on f))) (by rw [index_eq, CommitAndProve.run_bind, Indexed.Proof.run_reading, PMF.pure_bind]; rfl),
    Once.Proof.open_run (keys := (Kits.Proof.keys ..).withCommitKeys) rfl]
  simp only [Argument.opens, LinkingByKey.argument, Linking.argument, CommitKeys.argument, Seals.argumentBy, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Indexed.Proof.run_reading]; rfl
theorem sameIndex : (linked Y P key index).index = (linked Y P' key index).index := (index_eq (provider := P)).trans (index_eq (provider := P')).symm
variable {model safeguards}
theorem anyCheats {Answer : Type} {judge} {Wrong : _ → _ → Answer → Prop} {ε}
    (k : CheatsAtMost (linked Y P key index) (LinkingByKey.extractor _ _ ((Y.ahead P key index).extractor (Y.seals.extractor _ key index model safeguards))) judge Wrong ε) :
    CheatsAtMost (linked Y P' key index) (LinkingByKey.extractor _ _ ((Y.ahead P' key index).extractor (Y.seals.extractor _ key index model safeguards))) judge Wrong ε := fun a b St c p x y => by
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (k a b St c p x y)
  unfold Argument.withKeysAndTrace
  rw [← sameIndex (P := P)]
  exact congrArg _ (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl)
theorem anyBinding {β} (k : Binding (linked Y P key index) (LinkingByKey.extractor _ _ ((Y.ahead P key index).extractor (Y.seals.extractor _ key index model safeguards))) β) :
    Binding (linked Y P' key index) (LinkingByKey.extractor _ _ ((Y.ahead P' key index).extractor (Y.seals.extractor _ key index model safeguards))) β :=
  ⟨(anyCheats (P' := P') k.1 :), (anyCheats (P' := P') k.2 :), (anyCheats (P' := P') k.3 :), (anyCheats (P' := P') k.4 :)⟩
variable (P P') in
theorem sameVerifier : let A := linked Y P key index; let B := linked Y P' key index
    let E := (Y.ahead P key index).extractor (Y.seals.extractor _ key index model safeguards); let E' := (Y.ahead P' key index).extractor (Y.seals.extractor _ key index model safeguards)
    A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ A.index ≍ B.index ∧ A.verifyModel ≍ B.verifyModel ∧ A.verifySafeguards ≍ B.verifySafeguards ∧ A.verify ≍ B.verify ∧
      A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧ E.model ≍ E'.model ∧ E.safeguards ≍ E'.safeguards ∧ A.acceptsAll ≍ B.acceptsAll :=
  ⟨rfl, rfl, rfl, rfl, heq_of_eq sameIndex, .rfl, .rfl, heq_of_eq (by funext vk cm cm' r π; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl), .rfl, .rfl, .rfl, .rfl,
    heq_of_eq (by funext keys cm cm' ⟨k, c, r, π⟩; rcases r with _ | r <;> rcases π with _ | ⟨_ | _, _⟩ <;> rfl)⟩
end KL.Keyed.Kits.Outers.ByKit
namespace CommitAndProve.Preprocessing
variable {Key Model Safeguards Request : Type} {R R' : Relation Key Model Safeguards Request Unit} {A : Argument 256 Key Model Safeguards (Option Request)} {budget}
  (sub : ∀ key w s x, R.holds key w s x → R.takes key x → R'.holds key w s x ∧ R'.takes key x)
include sub
theorem Fair.inside {w s Z} (k : Fair R.withLinks A budget w s Z) : Fair R'.withLinks A budget w s Z := fun v x e =>
  ⟨fun r m => (sub _ _ _ _ ((k v x e).1 r m) ((k v x e).2.1 r m)).1, fun r m => (sub _ _ _ _ ((k v x e).1 r m) ((k v x e).2.1 r m)).2, (k v x e).2.2⟩
theorem Completeness.inside {α} (k : Completeness R'.withLinks A budget α) : Completeness R.withLinks A budget α := ⟨k.1, fun w s V Z f => k.2 w s V Z (f.inside sub)⟩
theorem ZeroKnowledge.inside {S ζ} (k : ZeroKnowledge R'.withLinks A budget S ζ) : ZeroKnowledge R.withLinks A budget S ζ := fun w s t V Z f => k w s t V Z (f.inside sub)
end CommitAndProve.Preprocessing
