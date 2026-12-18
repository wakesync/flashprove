-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRootSteps.lean: what the checks of KL/KeyedGRootSystem say, step by step. -/
import KL.KeyedGRootSystem
import KL.KeyedGOwnServes
import KL.OnceSchemeAny
import KL.KeyedTopKits
noncomputable section
namespace KL.Keyed.Kits.Root.Steps
open FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal Classical
open Outers.Own (modelDigest masterDigest eachGiven modelOf safeguardOf checkModelAt checkSafeguardAt)
variable {K : Kits} {Y : K.Outers} {compare : Twinned Y} {h : Hash}
theorem both {a b : Check Unit} : Check.at h (a >>= fun _ => b) = some () ↔ Check.at h a = some () ∧ Check.at h b = some () := by
  rw [Check.at_bind, Option.bind_eq_some_iff]; exact ⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩
theorem tested {d : DeterministicOracleAlgorithm Bool} {b : Check Unit} : Check.at h (liftM d >>= fun r => guard (r = true) >>= fun _ => b) = some () ↔ d.evaluate h = true ∧ Check.at h b = some () := by
  rw [Check.at_bind, Check.at_liftM, Option.bind_some, both, Check.at_guard, Option.ite_none_right_eq_some, and_iff_left rfl]
theorem part_iff {kit key stamp root} {x : KitFiles} : Check.at h (checkPart compare kit key stamp root x) = some () ↔
    (compare kit (modelDigest root) x.digest (x.bond, stamp)).evaluate h = true ∧ Check.at h (checkModelAt kit key [x.digest] x.file) = some () := tested
theorem own_iff {vk : OwnKey Y} {root masters} {x : KitFiles × Bytes} {link request proof} : Check.at h (checkOwn compare vk root masters x link request proof) = some () ↔ let kit := vk.1.1.1.1.1
    let model := modelOf kit [x.1.digest] x.1.file; let safeguard := safeguardOf kit masters x.2
    (compare kit (modelDigest root) x.1.digest (x.1.bond, vk.2)).evaluate h = true ∧
    (Check.at h (Once.checkUnder (K.modes kit).model (K.modes kit).randomString vk.1.2.1 model.1 model.2) = some () ∧ Check.at h (Once.checkUnder (K.part kit) (K.modes kit).randomString vk.1.2.2 safeguard.1 safeguard.2) = some ()) ∧
    (∀ l ∈ link, Check.at h (Once.checkLinks (K.part kit) vk.1.2 model.1 safeguard.1 l.1 l.2) = some ()) ∧
    Check.at h (Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.1.1.2, vk.1.1.2.1) vk.1.1.2.2 vk.1.1.1.2 (model.1.1, link.elim model.1.2 (·.1.1)) (safeguard.1.1, link.elim safeguard.1.2 (·.1.2)) request proof) = some () := by
  refine tested.trans (and_congr_right fun _ => both.trans ?_)
  simp only [Outers.Own.checkAt, both]
  cases link
  · exact ⟨fun ⟨_, a, b, c⟩ => ⟨⟨a, b⟩, nofun, c⟩, fun ⟨⟨a, b⟩, _, c⟩ => ⟨rfl, a, b, c⟩⟩
  · exact ⟨fun ⟨l, a, b, c⟩ => ⟨⟨a, b⟩, by rintro _ ⟨⟩; exact l, c⟩, fun ⟨⟨a, b⟩, l, c⟩ => ⟨l _ rfl, a, b, c⟩⟩
/-- Under brought seals: the twin passes, and the joined files pass at the key's kit. -/
theorem underSeals_iff (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) {named : Y.seals.Place × ℕ} {seals root masters} {x : KitFiles × Bytes} {link request proof} :
    Check.at h (checkUnderSeals compare named seals root masters x link request proof) = some () ↔ let kit := named.1.1
    (compare kit (modelDigest root) x.1.digest (x.1.bond, seals.2)).evaluate h = true ∧
    Once.Joined (Y.outer kit) (K.part kit) (K.Fits kit) h (named.1.2, seals.1.1) seals.1.2 named.2 (modelOf kit [x.1.digest] x.1.file) (safeguardOf kit masters x.2) link request proof := by
  dsimp only
  rw [Once.Proof.joined_iff (has _)]
  refine both.trans ((and_congr_right fun _ => both.trans (and_congr_right fun _ => own_iff)).trans ?_)
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨c, ⟨a, b⟩, d⟩, fun ⟨c, ⟨a, b⟩, d⟩ => ⟨a, b, c, d⟩⟩
/-- Under a key whose seals are taken, step 7 is step 7 under any bytes that pack them. -/
theorem own_iff_underSeals {vk : OwnKey Y} {packed root masters x link request proof} : let Z := Y.outer vk.1.1.1.1.1; let mode := vk.1.1.1.1.2
    Check.at h (Z.inner.take (mode, vk.1.1.2.1) vk.1.1.2.2) = some () → Z.own mode packed = vk.1.1.2.2 ∧ Z.once mode packed = vk.1.2 ∧ Check.at h (Z.take mode packed) = some () →
    (Check.at h (checkOwn compare vk root masters x link request proof) = some () ↔ Check.at h (checkUnderSeals compare vk.1.1.1 ((vk.1.1.2.1, packed), vk.2) root masters x link request proof) = some ()) := by
  obtain ⟨⟨⟨named, tag, sealed⟩, keys⟩, stamp⟩ := vk
  rintro Z mode taken ⟨a, b, c⟩
  unfold checkUnderSeals; dsimp only at a b ⊢
  rw [a, b]
  exact ⟨fun k => both.2 ⟨taken, both.2 ⟨c, k⟩⟩, fun k => (both.1 (both.1 k).2).2⟩
variable {R : K.Root} {P : R.Providers Y.Made} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)}
open Keyed.Proof.Sound in
/-- Step 7 with links reads the link of the key's kit. -/
theorem run_verify (hash : Hash) (keys) (vk : OwnKey Y) (root masters request) : ∀ (link : Option (Kits.Proof.Links K × Unit)) (x : (KitFiles × Bytes) × Keyed.Proof),
    ((pins compare P key index).linking.argument.verify (keys, vk) root masters (some request) (.inr (link, x))).run hash =
      PMF.pure (Check.at (endRule.on hash) (checkOwn compare vk root masters x.1 (Keyed.Top.linkAt vk.1.1.1.1.1 (link.map (·.1))) request x.2)).isSome
  | none, _ => run_decides ..
  | some _, _ => (CommitAndProve.run_bind ..).trans ((PMF.pure_bind ..).trans ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))))
end KL.Keyed.Kits.Root.Steps
