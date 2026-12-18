-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeSound.lean: binding and soundness under commit keys, from one game after the indexer. After KL/PathsSchemeSound and KL/PathsSchemeLate. -/
import KL.OnceSchemeCut
noncomputable section
namespace KL.Keyed.Once
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open CommitAndProve (OracleAlgorithm prob PrCoins)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof.Sound Indexed.Proof
local notation "Det" => DeterministicOracleAlgorithm
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {Y : Outer (Indexed.paired modes place)} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ} {index : Det (Key → Paths.Indexed Tag)}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits : Mode → List ClientRequest → Prop}
  {model : Commitment → QueryLog → Option Weights} {safeguard : Commitment → QueryLog → Option Safeguard} {ε : ℕ → ℝ≥0∞} {takes : (Bool → Paths.Indexed Tag) → Check Unit}
namespace Proof
variable (part) in
/-- What step 7 with links says, at any check of requests. -/
def lastStep {P : Type} (h : Hash) (keys : Option (Paths.Once modes.Name) × Option (Paths.Once modes.Name)) (check : Sealed → Sealed → Request → P → Check Unit) (model safeguard : Sealed) : Option Request → Link ⊕ (Option Link × P) → Bool
  | none, .inl link => (Check.at h (checkLinks part keys model safeguard link.1 link.2)).isSome
  | some request, .inr (none, proof) => (Check.at h (check model safeguard request proof)).isSome
  | some request, .inr (some link, proof) => (Check.at h (checkLinks part keys model safeguard link.1 link.2)).isSome && (Check.at h (check (model.1, link.1.1) (safeguard.1, link.1.2) request proof)).isSome
  | _, _ => false
theorem lastStep_iff {P h keys} {check : _ → _ → _ → P → _} {model safeguard : Sealed} {request link proof} : lastStep part h keys check model safeguard (some request) (.inr (link, proof)) = true ↔
    (∀ l ∈ link, Check.at h (checkLinks part keys model safeguard l.1 l.2) = some ()) ∧ Check.at h (check (model.1, link.elim model.2 (·.1.1)) (safeguard.1, link.elim safeguard.2 (·.1.2)) request proof) = some () := by
  cases link
  · exact isSome_unit.trans ⟨fun k => ⟨nofun, k⟩, And.right⟩
  · simp only [lastStep, Bool.and_eq_true, isSome_unit, Option.mem_def, Option.some.injEq, forall_eq', Option.elim_some]
theorem run_ahead (hash : Hash) (keys vk) (model safeguard : Sealed) : ∀ request proof, ((ahead Y part Fits provider key index).linking.argument.verify (keys, vk) model safeguard request proof).run hash =
    PMF.pure (lastStep part (endRule.on hash) (keys.1.2, keys.2.2) (Indexed.checkRequest Y.inner part Fits (vk.1.1, vk.2.1) vk.2.2 vk.1.2) model safeguard request proof)
  | none, .inl _ | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ | some _, .inl _ => rfl
theorem run_late (hash : Hash) (keys vk) (model safeguard : Sealed) : ∀ request proof, ((late Y part Fits provider key).linking.argument.verify (keys, vk) model safeguard request proof).run hash =
    PMF.pure (lastStep part (endRule.on hash) (keys.1.2, keys.2.2) (Late.checkRequest Y.inner part Fits vk) model safeguard request proof)
  | none, .inl _ | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans ((PMF.pure_bind ..).trans ?_))
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
  | none, .inr _ | some _, .inl _ => rfl
/-- A wrong request that passes on cut files passes on the joined ones. -/
theorem wrong_of (has : modes.safeguard = some part) {h log name tag sealed own keys} {cm cm' : Sealed} {π π' link proof} {r : Request} (packs : Y.own (key name).1 sealed = own ∧ Y.once (key name).1 sealed = keys ∧ Check.at h (Y.take (key name).1 sealed) = some ())
    (taken : Check.at h (Y.inner.take ((key name).1, tag) own) = some ()) (once : Check.at h (checkUnder modes.model modes.randomString keys.1 cm π) = some () ∧ Check.at h (checkUnder part modes.randomString keys.2 cm' π') = some ())
    (linked : ∀ l ∈ link, Check.at h (checkLinks part keys cm cm' l.1 l.2) = some ())
    (last : Check.at h (Indexed.checkRequest Y.inner part Fits ((key name).1, tag) own (key name).2 (cm.1, link.elim cm.2 (·.1.1)) (cm'.1, link.elim cm'.2 (·.1.2)) r proof) = some ())
    (wrong : ¬∃ w ∈ model cm.1 log, ∃ s ∈ safeguard cm'.1 log, (relation key Valid IsVerdict Admits).holds name w s r) :
    Y.Wrong takes part model safeguard Valid IsVerdict h (cm.1, cm'.1) log (.inr ((key name).2 :: r.words, r.reply, (((key name).1, tag), sealed, whole (cm, π) (cm', π') proof, linkFiles link), proof.evidence)) := by
  obtain ⟨rfl, packs, took⟩ := packs
  obtain ⟨-, outcome, batch, client, bitChecked⟩ := Indexed.Proof.request_iff.1 last
  have full := (batch_eq (model := (cm, π)) (safeguard := (cm', π')) has (mode := (_, tag)) packs once linked ⟨taken, took⟩ proof proof.client).trans batch
  refine ⟨rfl, _, (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, full, (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, client, Check.at_liftM ..⟩)⟩), fun ⟨w, a, s, b, valid, right⟩ => wrong ⟨w, a, s, b, valid, fun bits shown => right bits ?_⟩⟩
  obtain ⟨verdicts, read, looked⟩ := bitChecked bits shown
  simp only [Protocol.readSome, Check.at_bind, Check.at_guard, Check.at_mapM, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at read
  obtain ⟨_, ⟨le, -⟩, read⟩ := read
  obtain ⟨file, m, e⟩ := (mem_of_mapM read).2 _ (mem_of_lookup_nat looked)
  rw [evaluate_mapM]
  exact List.mem_map.2 ⟨file, (List.take_of_length_le le).symm ▸ m, e⟩
theorem ruled_bind {α β} (a : Det α) (f : α → Det β) : (a.bind f).underRule endRule = (a.underRule endRule).bind fun x => (f x).underRule endRule := by
  have assoc {α β γ} (a : Det α) (f : α → Det β) (g : β → Det γ) : (a.bind f).bind g = a.bind fun x => (f x).bind g := by induction a <;> simp only [DeterministicOracleAlgorithm.bind, *]
  induction a <;> simp only [DeterministicOracleAlgorithm.bind, DeterministicOracleAlgorithm.underRule, assoc, *]
theorem reading_bind {α β} (a : Det α) (f : α → Det β) : Indexed.reading endRule (a.bind f) = (Indexed.reading endRule a).bind fun x => Indexed.reading endRule (f x) := by
  have k {α β} (a : Det α) (f : α → Det β) : Wrap.alg (a.bind f) = (Wrap.alg a).bind fun x => Wrap.alg (f x) := by induction a <;> simp only [DeterministicOracleAlgorithm.bind, Wrap.alg, OracleAlgorithm.bind, *]
  simp only [Indexed.reading, ← alg_eq, ruled_bind, k]
end Proof
/-- All indexes of one run: those of the keys, then those of the commit proofs. -/
def both {P Q : Type} (index : Det P) (once : Det Q) : Det (P × Q) := index.bind fun made => once.bind fun seals => .done (made, seals)
namespace Proof
theorem both_eq {P Q} (a : Det P) (b : Det Q) (h) : (both a b).evaluate h = (a.evaluate h, b.evaluate h) := by simp only [both, through_evaluate_bind]; rfl
variable (Y part Fits provider key index) in
def aheadKeys (made : (Key → Paths.Indexed Tag) × (Bool → Paths.Indexed Tag)) := ((ahead Y part Fits provider key index).keys (Indexed.Proof.keys Y.inner part Fits _ key index endRule made.1) (Y.keys made.2)).withCommitKeys
theorem index_ahead : (ahead Y part Fits provider key index).linking.argument.index = (Indexed.reading endRule (both index Y.make)).bind fun made => .pure (some (aheadKeys Y part Fits provider key index made)) := by
  simp only [Linking.argument, CommitKeys.argument, Indexed.argumentBy, ahead, both, reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
variable (Y part Fits provider key) in
def lateKeys (made : Bool → Paths.Indexed Tag) := ((late Y part Fits provider key).keys (Late.Proof.namesBy Fits _ key endRule) (Y.keys made)).withCommitKeys
theorem index_late : (late Y part Fits provider key).linking.argument.index = (Indexed.reading endRule Y.make).bind fun made => .pure (some (lateKeys Y part Fits provider key made)) := by
  simp only [Linking.argument, CommitKeys.argument, Late.argumentBy, late, reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
end Proof
open KL.Keyed.Once.Proof
variable (has : modes.safeguard = some part) (honest : ∀ h, Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes (Y.make.evaluate h)) = some ())
section
variable (after : AnyFiles.After ((both index Y.make).underRule endRule) (Y.Wrong takes part model safeguard Valid IsVerdict) ε)
include after honest
theorem membersAhead : let O := ahead Y part Fits provider key index; let A := O.linking.argument; let E := O.linking.extractor (O.extractor (Indexed.extractor Y.inner part Fits _ key index model safeguard))
    CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
    CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b) := by
  constructor <;> refine cheats_of index_ahead (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ fun z ⟨e, yes, no⟩ => ?_) (after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) fun c (x : Bytes) => .inl (c.2.2.1.2, some (c.1.2 ++ x), none))
    exact ⟨⟨by rw [e, both_eq]; exact (honest _).2, loneFile (isSome_unit.1 yes), rfl⟩, fun k => (Option.isSome_iff_ne_none.1 (k.1 rfl)) no⟩
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ fun z ⟨e, yes, no⟩ => ?_) (after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) fun c (x : Bytes) => .inl (c.2.2.1.2, none, some (c.2.1.2 ++ x)))
    exact ⟨⟨by rw [e, both_eq]; exact (honest _).2, rfl, loneFile (isSome_unit.1 yes)⟩, fun k => (Option.isSome_iff_ne_none.1 (k.2 rfl)) no⟩
include has
theorem soundAhead (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash (Y.inner.take ((key name).1, made.tag) made.sealed) = some ()) : let O := ahead Y part Fits provider key index
    Soundness (relation key Valid IsVerdict Admits).withLinks O.linking.argument (O.linking.extractor (O.extractor (Indexed.extractor Y.inner part Fits _ key index model safeguard))) fun a b => ε (a + b) := by
  refine cheats_of index_ahead (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (run_ahead ..)) fun a b St committer prover few few' => ?_
  let sent := fun (c : Sealed × Sealed × ((Key → Paths.Indexed Tag) × (Bool → Paths.Indexed Tag)) × St) (x : Key × (Bytes × Bytes) × Option Request × (Link ⊕ (Option Link × Keyed.Proof))) => let own := c.2.2.1.1 x.1
    x.2.2.1.elim (Sum.inl (c.2.2.1.2, some (c.1.2 ++ x.2.1.1), some (c.2.1.2 ++ x.2.1.2))) fun r => Sum.inr ((key x.1).2 :: r.words, r.reply,
      ((((key x.1).1, own.tag), Y.pack (key x.1).1 own.sealed c.2.2.1.2, whole (c.1, x.2.1.1) (c.2.1, x.2.1.2) (Keyed.Proof.Sound.given x.2.2.2).2, linkFiles (Keyed.Proof.Sound.given x.2.2.2).1) : Y.Proof), (Keyed.Proof.Sound.given x.2.2.2).2.evidence)
  refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) sent)
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨e, yes, wrong⟩
  simp only [Bool.and_eq_true] at yes
  obtain ⟨⟨once, once'⟩, last⟩ := yes
  obtain rfl : made = _ := e.trans (both_eq ..)
  change ¬∃ w ∈ model cm.1 log, ∃ s ∈ safeguard cm'.1 log, ∀ r ∈ request, (relation key Valid IsVerdict Admits).holds name w s r at wrong
  rcases request with _ | r
  · exact ⟨⟨(honest _).2, loneFile (isSome_unit.1 once), loneFile (isSome_unit.1 once')⟩, fun ⟨a, b⟩ => wrong ⟨_, Option.get_mem (a rfl), _, Option.get_mem (b rfl), nofun⟩⟩
  obtain _ | ⟨link, proof⟩ := proof; · cases last
  obtain ⟨linked, last⟩ := lastStep_iff.1 last
  exact wrong_of (Admits := Admits) (takes := takes) has ((honest _).1.own (_, _) _ (taken ..)) (taken ..) ⟨isSome_unit.1 once, isSome_unit.1 once'⟩ linked last fun ⟨w, a, s, b, k⟩ => wrong ⟨w, a, s, b, by rintro _ ⟨⟩; exact k⟩
end
section
variable (after : AnyFiles.After (Y.make.underRule endRule) (Y.Wrong takes part model safeguard Valid IsVerdict) ε)
include after honest
theorem membersLate : let O := late Y part Fits provider key; let A := O.linking.argument; let E := O.linking.extractor (O.extractor (Late.extractor Y.inner part Fits _ key model safeguard))
    CheatsAtMost A E (fun keys cm _ (π : A.CommitProof) => A.verifyModel keys.1.1 cm π) (fun found _ _ => found = none) (fun a b => ε (a + b)) ∧
    CheatsAtMost A E (fun keys _ cm' (π : A.CommitProof) => A.verifySafeguards keys.1.2 cm' π) (fun _ found _ => found = none) fun a b => ε (a + b) := by
  constructor <;> refine cheats_of index_late (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ fun z ⟨e, yes, no⟩ => ?_) (after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) fun c (x : Bytes) => .inl (c.2.2.1, some (c.1.2 ++ x), none))
    exact ⟨⟨by rw [e]; exact (honest _).2, loneFile (isSome_unit.1 yes), rfl⟩, fun k => (Option.isSome_iff_ne_none.1 (k.1 rfl)) no⟩
  · refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ fun z ⟨e, yes, no⟩ => ?_) (after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) fun c (x : Bytes) => .inl (c.2.2.1, none, some (c.2.1.2 ++ x)))
    exact ⟨⟨by rw [e]; exact (honest _).2, rfl, loneFile (isSome_unit.1 yes)⟩, fun k => (Option.isSome_iff_ne_none.1 (k.2 rfl)) no⟩
include has
theorem soundLate : let O := late Y part Fits provider key
    Soundness (relation key Valid IsVerdict Admits).withLinks O.linking.argument (O.linking.extractor (O.extractor (Late.extractor Y.inner part Fits _ key model safeguard))) fun a b => ε (a + b) := by
  refine cheats_of index_late (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (run_late ..)) fun a b St committer prover few few' => ?_
  let sent := fun (c : Sealed × Sealed × (Bool → Paths.Indexed Tag) × St) (x : Key × (Bytes × Bytes) × Option Request × (Link ⊕ (Option Link × (Tag × Bytes) × Keyed.Proof))) =>
    let lone := Sum.inl (c.2.2.1, some (c.1.2 ++ x.2.1.1), some (c.2.1.2 ++ x.2.1.2))
    x.2.2.1.elim lone fun r => x.2.2.2.elim (fun _ => lone) fun y => Sum.inr ((key x.1).2 :: r.words, r.reply,
      ((((key x.1).1, y.2.1.1), Y.pack (key x.1).1 y.2.1.2 c.2.2.1, whole (c.1, x.2.1.1) (c.2.1, x.2.1.2) y.2.2, linkFiles y.1) : Y.Proof), y.2.2.evidence)
  refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) sent)
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨rfl, yes, wrong⟩
  simp only [Bool.and_eq_true] at yes
  obtain ⟨⟨once, once'⟩, last⟩ := yes
  change ¬∃ w ∈ model cm.1 log, ∃ s ∈ safeguard cm'.1 log, ∀ r ∈ request, (relation key Valid IsVerdict Admits).holds name w s r at wrong
  rcases request with _ | r
  · exact ⟨⟨(honest _).2, loneFile (isSome_unit.1 once), loneFile (isSome_unit.1 once')⟩, fun ⟨a, b⟩ => wrong ⟨_, Option.get_mem (a rfl), _, Option.get_mem (b rfl), nofun⟩⟩
  obtain _ | ⟨link, ⟨tag, sealed⟩, proof⟩ := proof; · cases last
  obtain ⟨linked, last⟩ := lastStep_iff.1 last
  obtain ⟨_, taken, last⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans last)
  exact wrong_of (Admits := Admits) (takes := takes) has ((honest _).1.own (_, _) _ taken) taken ⟨isSome_unit.1 once, isSome_unit.1 once'⟩ linked last fun ⟨w, a, s, b, k⟩ => wrong ⟨w, a, s, b, by rintro _ ⟨⟩; exact k⟩
end
end KL.Keyed.Once
