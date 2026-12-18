-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootTexts.lean: the check of the texts under a root, which is part of each yes. It gives reply and rule, whatever safeguard the proof names. -/
import KL.FinalRootOnce
import KL.FinalRootTurns
noncomputable section
namespace KL.Final
open KL.Klv KL.Visit FlashProve FlashProve.Compiler VerifiableInference
/-- **For a setup**, over one proof and many. -/
theorem Once.textsUnderRoot (setup : Setup) (formed : setup.FormedOnce) (root : Bond.Root) (shaped : TwinFormed setup root) (prover : setup.KeyedProver) :
    RepliesUnderRootOnce setup root (setup.onceSystem prover) id setup.ValidOutput setup.Gaps (withTwinOnce keyedErrorForMany) := (soundnessUnderRoot setup formed root shaped prover).1
/-- **For rooms.** -/
theorem Rooms.Once.textsUnderRoot {kinds} (rooms : Rooms kinds) (formed : rooms.FormedOnce) (room : rooms.Room) (root : Bond.Root) (shaped : TwinFormed (rooms.setup room) root) (prover : rooms.KeyedProver) :
    RepliesUnderRootOnce (rooms.setup room) root (rooms.onceSystem prover) (fun weights : rooms.Weights => weights.at room) rooms.ValidOutput (fun weights line gap => ∃ other, (rooms.setup other).Gaps (Rooms.Weights.at weights other) line gap)
      (withTwinOnce keyedErrorForMany) := (soundnessUnderRoot rooms formed room root shaped prover).1
variable {last : ℕ} (variants : List Token → List (List Token)) (roots : Fin (last + 1) → Bond.Root) {rows} (same : ∀ site, rowsOfRoot (roots site) = rows) (few : ∀ prompt, (variants prompt).length ≤ 42)
include same few
/-- **With commitments and twins at any time.** -/
theorem Once.textsUnderRootInTurns (setups : Fin (last + 1) → Setup) (formed : ∀ site, (setups site).FormedOnce) (shaped : ∀ site, TwinFormed (setups site) (roots site)) (prover : ∀ site, (setups site).KeyedProver) :
    let hold site := twinToOnce (setups site) (roots site); let Of site := OfTheRoot (setups site) (roots site); let system site := (setups site).onceSystem (prover site)
    SoundUnderRoot hold rows variants system (fun site rows weights prompt output => Of site rows weights ∧ (setups site).ValidOutput weights prompt output) (errorUnderRootInTurns last) ∧
    RuleSoundUnderRootInTurns variants hold rows system Of (fun site => (setups site).Gaps) (errorUnderRootInTurns last) :=
  have k := underRootInTurns variants roots same few setups formed shaped prover; ⟨k.1, k.2.2.2.2⟩
theorem Rooms.Once.textsUnderRootInTurns {kinds : Fin (last + 1) → ℕ → Bool} (kits : ∀ site, Rooms (kinds site)) (formed : ∀ site, (kits site).FormedOnce) (room : ∀ site, (kits site).Room)
    (shaped : ∀ site, TwinFormed ((kits site).setup (room site)) (roots site)) (prover : ∀ site, (kits site).KeyedProver) :
    let setup site := (kits site).setup (room site); let hold site := twinToOnce (setup site) (roots site); let Of site rows (weights : (kits site).Weights) := OfTheRoot (setup site) (roots site) rows (weights.at (room site))
    let system site := (kits site).onceSystem (prover site)
    SoundUnderRoot hold rows variants system (fun site rows weights prompt output => Of site rows weights ∧ (kits site).ValidOutput weights prompt output) (errorUnderRootInTurns last) ∧
    RuleSoundUnderRootInTurns variants hold rows system Of (fun site weights line gap => ∃ room, ((kits site).setup room).Gaps (Rooms.Weights.at weights room) line gap) (errorUnderRootInTurns last) :=
  have k := underRootInTurns variants roots same few kits formed room shaped prover; ⟨k.1, k.2.2.2.2⟩
end KL.Final
