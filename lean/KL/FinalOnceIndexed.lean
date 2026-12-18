-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceIndexed.lean: the system under all keys is the compile of an oracle proof with indexes, which is sound round by round. After KL/FinalIndexed. -/
import KL.IopOnceOurs
import KL.FinalIndexed
import KL.PathsOuterRecast
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace PublicFiles
variable (files : PublicFiles)
/-- **The indexes of the one-time proofs**, their layout in files, and what the compiler of KL/IopOnce makes of them. -/
abbrev onceIop : files.indexedIop.Onces := files.kernel.onces _
abbrev onceLayout : IndexedIop.OnceLayout files.Places := files.kernel.onceLayout files.onceFrame
def compiledOnce := files.onceIop.outer files.indexedLayout files.onceLayout files.kernel.bareKinds id
end PublicFiles
/-- **For one setup these are the compiler's output**: the verifier under all keys, with system and both bit checks. Protocols, commitments and extractors: keyed_isCompiled. -/
theorem once_isCompiled (setup : Setup) : setup.compiledOnce = setup.outer ∧
    (∀ prover : setup.KeyedProver, setup.onceSystem prover = (setup.compiledOnce.system (fun weights prompt => setup.nextToken weights prompt.tail) prover.1 prover.2).underRule endRule) ∧
    setup.onceBitCheck = (setup.compiledOnce.bitCheck false).underRule endRule ∧ setup.onceBitCheckSome = (setup.compiledOnce.bitCheckSome false).underRule endRule := by
  have e : setup.compiledOnce = setup.outer := Guarded.onces_eq ..
  refine ⟨e, fun _ => ?_, ?_, ?_⟩ <;> rw [e] <;> rfl
/-- **The oracle proof has the properties that the compiler asks**, if the schedules have the form: each keyed verifier is the direct one at the true word, all is sound round by round, with 2^-140 for each of three samples, and the layout is regular. -/
theorem onceIop_isSound (setup : Setup) (formed : setup.FormedOnce) : (setup.indexedIop.Inlines ∧ setup.indexedLayout.OneIndex) ∧ (setup.onceIop.Inlines ∧ setup.onceIop.Plain setup.indexedLayout setup.onceLayout) ∧
    ∃ errors, ∃ sound : setup.indexedIop.RoundByRound (fun _ => setup.ValidOutput) (fun _ => setup.IsVerdict) errors, ∃ _ : setup.onceIop.RoundByRound sound, (errors.string = setupError ∧ errors.index = 1 / 2 ^ 140) ∧
      setup.onceIop.Regular setup.indexedLayout setup.onceLayout setup.kernel.bareKinds id sound (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140)) (setup.kernel.calls + 2 * (47 + 2 ^ 45) + 2 ^ 47 + 9) 1 := by
  obtain ⟨c, -⟩ := Final.Proof.checked setup.accepted; obtain ⟨m⟩ := (Final.Proof.facts setup).2.1
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 setup.accepted; rw [Final.Proof.ahead_eq] at h
  have rare := (string_rare (Guarded.pieces_ok c.passes) (E := setup.kernel.Far) fun _ good => Listed.far_ok setup.meaning (before_ok h).2.2.2.1 setup.listed.1 good).trans Listed.rare
  have gives m w p o : (setup.kernel.relation w m p o → setup.ValidOutput w p o) ∧ ∀ s v, setup.kernel.IsRight m w.1 s.1 p o v → setup.IsVerdict w s p o v := ⟨(Final.Proof.relation_iff setup w m ..).1, fun _ _ => (Final.Proof.right_iff ..).1⟩
  exact ⟨⟨Guarded.Formed.inlines _ formed.1, Guarded.Formed.oneIndex _ _ formed.1⟩, formed.2.1.inlines .., _, _, formed.2.1.onceRounds _ c formed.1 rare gives, ⟨rfl, by simp [Guarded.indexedOdds, up]⟩,
    formed.2.1.onceRegular _ _ _ c formed.1 rare gives _ _ m (Final.Proof.apart _) (fun m => by rw [(Final.Proof.at_seats _ m).1]; simp) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num) formed.2.2⟩
/-- **The step to 4 and 5, from the general theorem** (IndexedIop.Onces.honest): what the verifier that holds the one-time words takes, the compiled verifier takes, pasted, with the packed seals. That verifier is the one under a key at the tagged first bytes (Once.system_isCompiled). -/
theorem once_bridgedAsCompiled (setup : Setup) (formed : setup.FormedOnce) (hash) : let Y := setup.compiledOnce; let made := Y.make.evaluate hash
    Y.Bridges (Y.inner.held (Y.direct made)) (Y.stamp made) hash :=
  let k := (onceIop_isSound setup formed).2.1; Outer.bridges (IndexedIop.Onces.honest _ _ k.1 k.2 hash)
end KL.Final
