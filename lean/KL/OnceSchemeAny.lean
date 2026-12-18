-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeAny.lean: steps 5 and 7 under commit keys are the check of KL/PathsOuter on the joined files, and they are sound under any seals that pass. After KL/PathsSchemeTie and KL/PathsSchemeAny. -/
import KL.OnceSchemeSound
import KL.PathsSchemeMeasure
noncomputable section
namespace KL.Keyed.Once
open FlashProve FlashProve.Compiler VerifiableInference Paths Keyed.Proof.Sound
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} (Y : Outer (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop)
  (provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag))
/-- The keys that a tag and packed seals give at a mode. -/
def keysUnder (mode : Mode) (seals : Tag × Bytes) : (ahead Y part Fits provider key index).linking.argument.Keys := let own : Paths.Indexed Tag := ⟨seals.1, Y.own mode seals.2, default, [], default⟩
  ((ahead Y part Fits provider key index).keys (Indexed.Proof.keys Y.inner part Fits _ key index endRule fun _ => own) (Y.once mode seals.2)).withCommitKeys
/-- **Steps 5 and 7 under seals that the provider brings**: all seals are checked, and then stand in the keys. -/
def acceptsUnderSeals (model safeguard : Sealed) (x : (Tag × Bytes) × Key × (Bytes × Bytes) × Option Request × (Link ⊕ (Option Link × Keyed.Proof))) : OracleAlgorithm 256 Bool := let mode := (key x.2.1).1
  (decides (Y.inner.take (mode, x.1.1) (Y.own mode x.1.2) >>= fun _ => Y.take mode x.1.2)).bind fun taken =>
    ((ahead Y part Fits provider key index).linking.argument.acceptsAll (keysUnder Y part Fits provider key index mode x.1) model safeguard x.2).bind fun yes => .pure (taken && yes)
/-- The files are cut at their heads, the request fits, the check on the joined files passes and, with bits, the bit check of some slots reads them at the client's slot. -/
def Joined (h : Hash) (mode : Mode × Tag) (sealed : Bytes) (scoreClass : ℕ) (model safeguard : Sealed × Bytes) (link : Option Link) (request : Request) (proof : Keyed.Proof) : Prop :=
  let prompt := scoreClass :: request.words; let joined client : Y.Proof := (mode, sealed, { whole model safeguard proof with client }, linkFiles link)
  ((model.1.2.length = headLength modes.model ∧ safeguard.1.2.length = headLength part) ∧ ∀ l ∈ link, l.1.1.length = headLength modes.model ∧ l.1.2.length = headLength part) ∧ Fits (place mode) prompt request.reply ∧
    (Check.at h (Y.check false model.1.1 prompt request.reply (joined proof.client))).isSome = true ∧
    ∀ bits ∈ request.bits, (Check.at h (Y.readSome (model.1.1, safeguard.1.1) (joined []) proof.evidence)).bind (·.lookup (number ((proof.client.drop 1).take 4))) = some bits
variable {Y part Fits provider key index} {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop}
  {model : Commitment → QueryLog → Option Weights} {safeguard : Commitment → QueryLog → Option Safeguard} {ε : ℕ → ℝ≥0∞} {Admits : Mode → List ClientRequest → Prop} {takes} (has : modes.safeguard = some part)
open KL.Keyed.Once.Proof
namespace Proof
theorem linked_long {N A : Type} [DecidableEq N] {p : Committed N A} {h pieces link K sealed π} (yes : Check.at h (checkLinked p pieces link K sealed π) = some ()) : sealed.2.length = headLength p := by
  cases K <;> exact (Keyed.Proof.once_iff.1 yes).1.2
include has
theorem joined_iff {h mode sealed scoreClass} {model safeguard : Sealed × Bytes} {link request proof} : Joined Y part Fits h mode sealed scoreClass model safeguard link request proof ↔ let K := Y.once mode.1 sealed
    (Check.at h (Y.inner.take mode (Y.own mode.1 sealed)) = some () ∧ Check.at h (Y.take mode.1 sealed) = some ()) ∧
    (Check.at h (checkUnder modes.model modes.randomString K.1 model.1 model.2) = some () ∧ Check.at h (checkUnder part modes.randomString K.2 safeguard.1 safeguard.2) = some ()) ∧
    (∀ l ∈ link, Check.at h (checkLinks part K model.1 safeguard.1 l.1 l.2) = some ()) ∧
    Check.at h (Indexed.checkRequest Y.inner part Fits mode (Y.own mode.1 sealed) scoreClass (model.1.1, link.elim model.1.2 (·.1.1)) (safeguard.1.1, link.elim safeguard.1.2 (·.1.2)) request proof) = some () := by
  refine ⟨fun ⟨long, fits, yes, bits⟩ => ?_, fun ⟨taken, once, linked, last⟩ => ?_⟩; swap
  · obtain ⟨fits, found, batch, client, bitChecked⟩ := Indexed.Proof.request_iff.1 last
    have full client := (batch_eq has rfl once linked taken proof client).trans batch
    exact ⟨⟨⟨(under_iff.1 once.1).1.2, (under_iff.1 once.2).1.2⟩, fun l m => ⟨linked_long (links_iff.1 (linked l m)).1, linked_long (links_iff.1 (linked l m)).2⟩⟩, fits,
      isSome_unit.2 ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, full _, client⟩)), fun b m => let ⟨v, x, y⟩ := bitChecked b m; Option.bind_eq_some_iff.2 ⟨v, (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, full _, x⟩), y⟩⟩
  obtain ⟨found, batch, client⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans (isSome_unit.1 yes))
  have back {n : ℕ} {c : Commitment} {head tail : Bytes} (e : head.length = n) : cut n (c, head ++ tail) = ((c, head), tail) := by rw [cut, List.take_left' e, List.drop_left' e]
  obtain ⟨taken, ⟨a, a'⟩, b, b'⟩ := once_of_batch has batch
  simp only [whole, back long.1.1, back long.1.2] at a b
  have linked : ∀ l ∈ link, Check.at h (checkLinks part (Y.once mode.1 sealed) model.1 safeguard.1 l.1 l.2) = some () := by
    rintro l rfl
    have x := a' _ rfl; have y := b' _ rfl
    simp only [whole, back (long.2 l rfl).1, back (long.2 l rfl).2] at x y; exact links_iff.2 ⟨x, y⟩
  have full client := batch_eq has rfl ⟨a, b⟩ linked taken proof client
  refine ⟨taken, ⟨a, b⟩, linked, Indexed.Proof.request_iff.2 ⟨fits, found, (full proof.client).symm.trans batch, client, fun v m => ?_⟩⟩
  obtain ⟨verdicts, x, y⟩ := Option.bind_eq_some_iff.1 (bits v m)
  obtain ⟨_, z, x⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans x)
  cases z.symm.trans ((full []).trans ((full proof.client).symm.trans batch)); exact ⟨verdicts, x, y⟩
theorem cut_of_batch {h mode sealed c} {files : ProofFiles} {links : LinkFiles} {found} (yes : Check.at h (Y.batch (c, files.safeguardCommitment) (mode, sealed, files, links)) = some found) : let n := headLength modes.model; let n' := headLength part
    ((files.weights.take n).length = n ∧ (files.safeguardWeights.take n').length = n') ∧ (∀ file ∈ links.1, (file.take n).length = n) ∧ ∀ file ∈ links.2, (file.take n').length = n' :=
  let ⟨_, a, b⟩ := once_of_batch has yes
  ⟨⟨(under_iff.1 a.1).1.2, (under_iff.1 b.1).1.2⟩, fun _ m => linked_long (a.2 _ m), fun _ m => linked_long (b.2 _ m)⟩
end Proof
include has
/-- At the indexer's keys, with its seals packed. -/
theorem run_ahead_joined (hash : Hash) (made once) (name : Key) (honest : Y.Honest (endRule.on hash) once) (taken : Check.at (endRule.on hash) (Y.inner.take ((key name).1, (made name).tag) (made name).sealed) = some ()) (model safeguard : Sealed × Bytes) (link request proof) :
    ((ahead Y part Fits provider key index).linking.argument.acceptsAll (aheadKeys Y part Fits provider key index (made, once)) model.1 safeguard.1 (name, (model.2, safeguard.2), some request, .inr (link, proof))).run hash =
      PMF.pure (decide (Joined Y part Fits (endRule.on hash) ((key name).1, (made name).tag) (Y.pack (key name).1 (made name).sealed once) (key name).2 model safeguard link request proof)) := by
  obtain ⟨a, b, c⟩ := honest.own _ _ taken
  refine (run_acceptsAll (A := (ahead Y part Fits provider key index).linking.argument) hash (run_decides ..) (run_decides ..) (run_ahead ..)).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 ?_))
  rw [decide_eq_true_iff, joined_iff has]; dsimp only at a b c ⊢; rw [a, b]
  simp only [Bool.and_eq_true, isSome_unit]
  exact (and_congr_right' lastStep_iff).trans (and_iff_right ⟨taken, c⟩).symm
theorem run_late_joined (hash : Hash) (once) (name : Key) (honest : Y.Honest (endRule.on hash) once) (tag sealed) (e : Y.own (key name).1 (Y.pack (key name).1 sealed once) = sealed) (model safeguard : Sealed × Bytes) (link request proof) :
    ((late Y part Fits provider key).linking.argument.acceptsAll (lateKeys Y part Fits provider key once) model.1 safeguard.1 (name, (model.2, safeguard.2), some request, .inr (link, (tag, sealed), proof))).run hash =
      PMF.pure (decide (Joined Y part Fits (endRule.on hash) ((key name).1, tag) (Y.pack (key name).1 sealed once) (key name).2 model safeguard link request proof)) := by
  refine (run_acceptsAll (A := (late Y part Fits provider key).linking.argument) hash (run_decides ..) (run_decides ..) (run_late ..)).trans (congrArg PMF.pure (Bool.eq_iff_iff.2 ?_))
  rw [decide_eq_true_iff, joined_iff has]; simp only [Bool.and_eq_true, isSome_unit]
  refine ⟨fun ⟨u, v⟩ => ?_, fun ⟨⟨u, _⟩, v⟩ => ?_⟩
  · obtain ⟨linked, last⟩ := lastStep_iff.1 v
    obtain ⟨_, taken, last⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans last)
    obtain ⟨a, b, c⟩ := honest.own ((key name).1, tag) _ taken; dsimp only at a b c; rw [a, b]; exact ⟨⟨taken, c⟩, u, linked, last⟩
  rw [e] at u v; obtain ⟨-, b, -⟩ := honest.own (_, _) _ u; dsimp only at b; rw [b] at v
  exact ⟨v.1, lastStep_iff.2 ⟨v.2.1, (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨_, u, v.2.2⟩)⟩⟩
theorem run_underSeals (hash : Hash) (tag sealed) (name : Key) (model safeguard : Sealed × Bytes) (link request proof) :
    (acceptsUnderSeals Y part Fits provider key index model.1 safeguard.1 ((tag, sealed), name, (model.2, safeguard.2), some request, .inr (link, proof))).run hash =
      PMF.pure (decide (Joined Y part Fits (endRule.on hash) ((key name).1, tag) sealed (key name).2 model safeguard link request proof)) := by
  rw [acceptsUnderSeals, CommitAndProve.run_bind, run_decides, PMF.pure_bind, CommitAndProve.run_bind]
  erw [run_acceptsAll hash (run_decides ..) (run_decides ..) (run_ahead ..), PMF.pure_bind]
  refine congrArg PMF.pure (Bool.eq_iff_iff.2 ?_)
  rw [decide_eq_true_iff, joined_iff has]; simp only [Bool.and_eq_true, isSome_unit, Check.at_bind, Option.bind_eq_some_iff]
  exact and_congr ⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩ (and_congr_right' lastStep_iff)
theorem soundUnderSeals (plain : (both index Y.make).underRule endRule = both index Y.make) (after : AnyFiles.After (both index Y.make) (Y.Wrong takes part model safeguard Valid IsVerdict) ε)
    (unpack : Mode → Bytes → Bool → Paths.Indexed Tag) (unpacks : ∀ h mode sealed, Y.keys (unpack mode sealed) = Y.once mode sealed ∧ (Check.at h (Y.take mode sealed) = some () → Check.at h (takes (unpack mode sealed)) = some ())) :
    let O := ahead Y part Fits provider key index
    CheatsAtMost O.linking.argument (O.linking.extractor (O.extractor (Indexed.extractor Y.inner part Fits _ key index model safeguard))) (fun _ => acceptsUnderSeals Y part Fits provider key index)
      (fun found found' x => ¬∃ w ∈ found, ∃ s ∈ found', (relation key Valid IsVerdict Admits).withLinks.holds x.2.1 w s x.2.2.2.1) fun a b => ε (a + b) := by
  rw [← plain] at after
  refine Indexed.Proof.cheats_of index_ahead (fun hash _ _ _ _ => by
      rw [acceptsUnderSeals, CommitAndProve.run_bind, run_decides, PMF.pure_bind, CommitAndProve.run_bind]
      erw [run_acceptsAll hash (run_decides ..) (run_decides ..) (run_ahead ..), PMF.pure_bind]; rfl) fun a b St committer prover few few' => ?_
  let sent := fun (c : Sealed × Sealed × ((Key → Paths.Indexed Tag) × (Bool → Paths.Indexed Tag)) × St) (y : (Tag × Bytes) × Key × (Bytes × Bytes) × Option Request × (Link ⊕ (Option Link × Keyed.Proof))) => let x := y.2
    x.2.2.1.elim (Sum.inl (unpack (key x.1).1 y.1.2, some (c.1.2 ++ x.2.1.1), some (c.2.1.2 ++ x.2.1.2))) fun r => Sum.inr ((key x.1).2 :: r.words, r.reply,
      ((((key x.1).1, y.1.1), y.1.2, whole (c.1, x.2.1.1) (c.2.1, x.2.1.2) (Keyed.Proof.Sound.given x.2.2.2).2, linkFiles (Keyed.Proof.Sound.given x.2.2.2).1) : Y.Proof), (Keyed.Proof.Sound.given x.2.2.2).2.evidence)
  refine le_trans (MeasureTheory.lintegral_mono fun hash => CommitAndProve.prob_mono _ ?_) (after a b _ _ _ committer (fun c => prover c.2.2) few (fun _ => few' _) (fun c => (c.1.1, c.2.1.1)) sent)
  rintro ⟨⟨⟨cm, cm', made, st⟩, log⟩, ⟨tag, sealed⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨-, yes, wrong⟩
  simp only [Bool.and_eq_true, isSome_unit, Check.at_bind, Option.bind_eq_some_iff] at yes
  obtain ⟨⟨_, taken, took⟩, ⟨once, once'⟩, last⟩ := yes
  change ¬∃ w ∈ model cm.1 log, ∃ s ∈ safeguard cm'.1 log, ∀ r ∈ request, (relation key Valid IsVerdict Admits).holds name w s r at wrong
  rcases request with _ | r
  · obtain ⟨e, k⟩ := unpacks (endRule.on hash) (key name).1 sealed
    exact ⟨⟨k took, by rw [e]; exact loneFile once, by rw [e]; exact loneFile once'⟩, fun ⟨a, b⟩ => wrong ⟨_, Option.get_mem (a rfl), _, Option.get_mem (b rfl), nofun⟩⟩
  obtain _ | ⟨link, proof⟩ := proof; · cases last
  obtain ⟨linked, last⟩ := lastStep_iff.1 last
  exact wrong_of (Admits := Admits) (takes := takes) has ⟨rfl, rfl, took⟩ taken ⟨once, once'⟩ linked last fun ⟨w, a, s, b, k⟩ => wrong ⟨w, a, s, b, by rintro _ ⟨⟩; exact k⟩
end KL.Keyed.Once
