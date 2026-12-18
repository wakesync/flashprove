-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsSteps.lean: what the checks of KL/KeyedOnceKitsIndexed say, and the kits that hold the one-time indexes. -/
import KL.KeyedOnceKitsIndexed
import KL.KeyedKitsWrap
import KL.OnceSchemeSound
noncomputable section
namespace KL.Keyed.Kits.Outers
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound
local notation "Det" => DeterministicOracleAlgorithm
variable {K : Kits} (Y : K.Outers)
/-- The same provider and seals, over the kits whose verifiers hold these one-time indexes. -/
def heldBy (made : Y.Made) (P : K.Provider) : (Y.held made).Provider := ⟨P.service, P.Randomness, P.sample, P.releaseModel, P.releaseSafeguard, P.begin, P.modelCoins, P.safeguardCoins⟩
abbrev heldSeals (made : Y.Made) : (Y.held made).Seals := ⟨Y.Mode, Y.Tag, Y.place, fun kit => (Y.outer kit).inner.held ((Y.outer kit).direct (made kit))⟩
/-- The honest indexers' keys fit their indexes, and their seals are taken. -/
def Honest (takes : K.Kit → (Bool → Paths.Indexed Y.Tag) → Check Unit) : Prop := ∀ h kit, let made := (Y.outer kit).make.evaluate h; (Y.outer kit).Honest h made ∧ Check.at h (takes kit made) = some ()
namespace Proof
variable {Y} {provider : Y.Made → K.Provider} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)} {h : Hash} {keys : Held K} {sealed : K.Kit → Sealed} {proof : K.Kit → Bytes}
theorem model_iff : Check.at h (checkModel keys sealed proof) = some () ↔
    ∀ kit, (sealed kit).1 = (sealed 0).1 ∧ Check.at h (Once.checkUnder (K.modes kit).model (K.modes kit).randomString (keys kit) (sealed kit) (proof kit)) = some () := by
  simp only [checkModel, forAll, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, at_forM, List.mem_finRange, forall_true_left, forall_and]
  exact ⟨fun ⟨_, ⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨(), ⟨a, trivial⟩, b⟩⟩
theorem safeguards_iff : Check.at h (checkSafeguards keys sealed proof) = some () ↔
    ∀ kit, (sealed kit).1 = (sealed (K.leader kit)).1 ∧ Check.at h (Once.checkUnder (K.part kit) (K.modes kit).randomString (keys kit) (sealed kit) (proof kit)) = some () := by
  simp only [checkSafeguards, forAll, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, at_forM, List.mem_finRange, forall_true_left, forall_and]
  exact ⟨fun ⟨_, ⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨(), ⟨a, trivial⟩, b⟩⟩
theorem links_iff {keys : Held K × Held K} {model safeguard link proof} : Check.at h (checkLinks keys model safeguard link proof) = some () ↔
    ∀ kit, Check.at h (Once.checkLinks (K.part kit) (keys.1 kit, keys.2 kit) (model kit) (safeguard kit) (link kit) (proof kit)) = some () := by
  simp only [checkLinks, forAll, at_forM, List.mem_finRange, forall_true_left]
variable (Y) in
/-- What step 7 with links says. -/
def lastStep (h : Hash) (keys : Held K × Held K) (vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes) (model safeguard : K.Kit → Sealed) : Option Request → Kits.Proof.Links K ⊕ (Option (Kits.Proof.Links K) × Keyed.Proof) → Bool
  | none, .inl link => (Check.at h (checkLinks keys model safeguard link.1 link.2)).isSome
  | some request, .inr (none, proof) => (Check.at h (Y.seals.checkAt vk model safeguard request proof)).isSome
  | some request, .inr (some link, proof) => let now := Seals.onLink (model, safeguard) link.1
      (Check.at h (checkLinks keys model safeguard link.1 link.2)).isSome && (Check.at h (Y.seals.checkAt vk now.1 now.2 request proof)).isSome
  | _, _ => false
theorem run_verify (hash : Hash) (keys vk) (model safeguard : K.Kit → Sealed) : ∀ request proof, ((Y.ahead provider key index).linking.argument.verify (keys, vk) model safeguard request proof).run hash =
    PMF.pure (lastStep Y (endRule.on hash) (fun kit => (keys.1.2 kit).1, fun kit => (keys.2.2 kit).1) vk model safeguard request proof)
  | none, .inl _ | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ | some _, .inl _ => rfl
theorem lastStep_iff {keys vk} {model safeguard : K.Kit → Sealed} {request link proof} : lastStep Y h keys vk model safeguard (some request) (.inr (link, proof)) = true ↔ let kit := vk.1.1.1
    (∀ l ∈ link, Check.at h (checkLinks keys model safeguard l.1 l.2) = some ()) ∧ Check.at h (Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.2, vk.2.1) vk.2.2 vk.1.2
      ((model kit).1, link.elim (model kit).2 (·.1 kit |>.1)) ((safeguard kit).1, link.elim (safeguard kit).2 (·.1 kit |>.2)) request proof) = some () := by
  cases link
  · exact isSome_unit.trans ⟨fun k => ⟨nofun, k⟩, And.right⟩
  · simp only [lastStep, Bool.and_eq_true, isSome_unit, Option.mem_def, Option.some.injEq, forall_eq', Option.elim_some]; rfl
variable (Y provider key index) in
/-- The keys, from the indexes of batches and of commit proofs. -/
def allKeys (made : (Key → Paths.Indexed Y.Tag) × Y.Made) := ((Y.ahead provider key index).keys (Seals.Proof.keys Y.seals _ key index endRule made.1) (Y.keysOf made.2)).withCommitKeys
theorem index_eq : (Y.ahead provider key index).linking.argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made => .pure (some (allKeys Y provider key index made)) := by
  simp only [Linking.argument, CommitKeys.argument, Seals.argumentBy, ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem make_eq : Y.make.evaluate h = fun kit => (Y.outer kit).make.evaluate h := DeterministicOracleAlgorithm.evaluate_each ..
end Proof
end KL.Keyed.Kits.Outers
