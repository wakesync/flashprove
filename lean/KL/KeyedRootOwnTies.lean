-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootOwnTies.lean: the ties of KL/KeyedGRootTies at the public parameters of KL/KeyedRootOwn. -/
import KL.KeyedRootOwn
import KL.KeyedGRootTies
noncomputable section
namespace KL.Keyed.OwnRoot.Proof
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme CheatsAtMost)
open Keyed.Top (cutAtHeads proofOfFiles)
open Keyed.Kits.Outers.Own (only modelDigest masterDigest)
open Keyed.Kits.Root (KitFiles)
open OneSetup (Pinned)
open SeveralKits (Par)
open Quick.Run (L)
open scoped ENNReal Classical
open Keyed.Proof.Sound
attribute [local irreducible] blake2b
variable [Lifetime] {copies : ℕ} {pp : PublicParameters} (passes : pp.Passes copies)
theorem twin_iff {kit root own bond stamp} : (passes.tree.under.twinOnce kit root own (bond, stamp)).evaluate (endRule.on blake2b) = true ↔ TwinPasses passes kit root own bond stamp := by
  rw [TwinPasses, Sets.UnderRoot.twinOnce_eq]
attribute [local irreducible] readKept writeKept Entry.noteOf Hash.blake in
open KL.Main KL.Bond KL.Cards KL.Paths in
theorem twinPasses_iff_program (kit : pp.kits.Kit) (room) {pin pin' texts texts' statement tokens head stamp} (read : ((pp.kits.kit kit).room room).Read pin texts statement tokens) :
    let R := pp.twins.root (pp.twinOf kit); (∀ B, Main.papers texts' = .ok (B, true) → Bond.rootOf B (Main.laidOf texts').1 R.proofs = R) →
    ∀ kept ∈ Bond.keepTold statement tokens R.proofs pin pin' texts texts' head, ∀ out ∈ Bond.sealing (Hash.blake false kept) kept stamp,
      ∃ tag : Tag, (((pp.kits.kit kit).room room).kernel.hasIndex false → tag.1 = (L stamp).take 64) ∧ ∀ log root own (files : Cards.Rooted.Files),
        Bond.exit (Bond.onKept false log root own files (Hash.blake false out) out) ((Entry.noteOf out).endsWith ". ") ≠ 1 ↔ TwinPasses passes kit root own (files.given false root own) (tag, (L stamp).drop 64) := by
  intro R is kept m out seals
  let T := passes.tree; let first := (T.sets kit).setup (T.under.room kit); let setup := (T.sets kit).setup room
  replace read : setup.Read pin texts statement tokens := read
  have alike : setup.schedules.model = first.schedules.model := ((T.sets kit).alike room).programs.1
  have indexed : first.kernel.hasIndex false = setup.kernel.hasIndex false := congrArg (·.part.near.isSome) alike.symm
  have each log root own (files : Cards.Rooted.Files) : ∃ tag : Tag, (setup.kernel.hasIndex false → tag.1 = (L stamp).take 64) ∧
      Bond.onKept false log root own files (Hash.blake false out) out = (T.under.twinOnce kit root own (files.given false root own, tag, (L stamp).drop 64)).evaluate (endRule.on blake2b) := by
    obtain ⟨keeps, -⟩ := Bond.keepTold_eq _ _ _ _ _ _ _ m
    unfold Bond.keep at keeps
    obtain e | ⟨-, -, T', B, b, d, -, -, -, e⟩ := Bond.onTexts_eq false statement tokens R.proofs pin pin' texts texts' none _ <;> rw [e] at keeps; · cases keeps
    cases read.read.1.symm.trans b; rw [read.read.2, is B d] at keeps
    simp only [keepOn, Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at keeps
    obtain ⟨K, ahead, r, rfl⟩ := keeps
    obtain ⟨tag, tagged, same⟩ := Bond.onSealed_eq ahead r seals first.kernel.bareKinds id log root own files
    rw [UnderRoot.Pinned.Proof.anyRoom alike (Option.isSome_of_mem ahead) (T.under.taken kit)] at same
    exact ⟨tag, tagged, same.trans (T.under.twinOnce_eq kit root own (files.given false root own, tag, (L stamp).drop 64) blake2b)⟩
  obtain ⟨tag, tagged, -⟩ := each false default default ⟨by constructor <;> exact .empty, (none, none), default, []⟩
  refine ⟨tag, tagged, fun log root own files => ?_⟩
  obtain ⟨tag', tagged', same⟩ := each log root own files
  have e : T.under.twinOnce kit root own (files.given false root own, tag', (L stamp).drop 64) = T.under.twinOnce kit root own (files.given false root own, tag, (L stamp).drop 64) := by
    by_cases has : setup.kernel.hasIndex false
    · rw [show tag' = tag from Subtype.ext ((tagged' has).trans (tagged has).symm)]
    exact Tree.twinOnce_bare (indexed ▸ has) ..
  rw [same, e, ← twin_iff]
  generalize DeterministicOracleAlgorithm.evaluate _ _ = said
  have exits : ∀ a b, Bond.exit a b ≠ 1 ↔ a = true := by decide
  exact exits ..
section
open KL.Main KL.Hash
attribute [local irreducible] Entry.committing Entry.committingBase Entry.split Entry.sealingAll blake Entry.noteOf in
theorem commit_isInTheGame (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.kits.Kit) (room) {own bond stamp build kept sealed out}
    (keeps : ((passes.each kit).rooms.setup room).KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) {guard text log file} : let told := bif guard then c.2 (pp.guardOf kit) else own
    (guard = false → TwinPasses passes kit c.1 own bond stamp) →
    ((∃ digest, Entry.committing guard text log told build digest out file) ∨ ∃ part mine d other otherPart otherOwn d' digest digest', Entry.split build d out = some (part, mine) ∧ Entry.split build d' other = some (otherPart, otherOwn) ∧
      (Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) ∧ Entry.committingBase guard text log told build digest mine digest' otherPart file) → ∀ trace, let T := passes.tree
      let once := Keyed.Once.Proof.unpack ((pp.kits.kit kit).room 0).kernel ((pp.kits.kit kit).room room).kernel.ownLength (L sealed)
      (bif guard then ((T.beside.sets kit).safeguardExtractor told trace).isSome else (T.extractor c.1 trace).isSome) = true ∨ T.WrongOnDigests (endRule.on blake2b) c trace ⟨kit, (own, bond, stamp), .inl (once, guard, L file)⟩ := by
  intro told tied yes trace
  have k := Own.Proof.committed (rooms := passes.tree.beside.sets kit) (room := room) (passes.formed.2.1 kit) fun places => yes.elim (fun ⟨_, yes⟩ => Final.Once.commit_atTheProgram keeps seals yes places)
    fun ⟨_, _, _, _, _, _, _, _, _, a, b, apart, yes⟩ => (Final.Once.commitOnABase_atTheProgram keeps seals a b apart yes places).2
  refine (em _).imp_right fun no => ?_
  cases guard
  · exact ⟨(twin_iff passes).2 (tied rfl), k, Option.not_isSome_iff_eq_none.1 no⟩
  · exact ⟨k, Option.not_isSome_iff_eq_none.1 no⟩
end
end KL.Keyed.OwnRoot.Proof
