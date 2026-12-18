-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSealedRooms.lean: statements 4 and 5 for rooms whose files are first sealed under the hash function of the game, as in 22. The limits of KL/FinalSealed‡ hold. -/
import KL.SealedRooms
noncomputable section
namespace KL.Final.Rooms
open KL.Klv KL.Main KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped Classical
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
/-- The texts of all rooms. What stands behind a digest in bytes that the rooms share is the same in all. -/
structure Read (rooms : Rooms kinds) where
  texts : rooms.Room → Sources
  statement : rooms.Room → Option String
  read : ∀ room, ∃ pin tokens, (rooms.setup room).Read pin (texts room) (statement room) tokens
  same : ∀ room, let files := rooms.files room; let first := rooms.files 0
    (∀ part < 2, (rolesOf part).map (texts room) = (rolesOf part).map (texts 0)) ∧ ((rooms.setup room).part (statement room) = (rooms.setup 0).part (statement 0) ∧
      (rooms.setup room).modelPart (statement room) = (rooms.setup 0).modelPart (statement 0)) ∧ reading files.schedules files.layout = reading first.schedules first.layout
/-- As Final.sealing. -/
def Read.sealing (read : rooms.Read) : DeterministicOracleAlgorithm rooms.Seal := do
  let T := (rooms.files 0).schedules
  let own ← (List.finRange _).mapM fun room => do
    let U := (rooms.files room).schedules; let keyed ← keying U (read.statement room)
    pure (← firstUnder (read.texts room) { U with states := keyed.1, indexFrame := keyed.2 } 2 64, keyed)
  pure ⟨← modelFraming T (rooms.files 0).layout ((rooms.setup 0).modelPart (read.statement 0)), ← guardFraming T (rooms.files 0).layout ((rooms.setup 0).part (read.statement 0)), ← firstUnder (read.texts 0) T 0 128, ← firstUnder (read.texts 0) T 1 128,
    (own.getD · default |>.1), (own.getD · default |>.2.1), (own.getD · default |>.2.2), none⟩
namespace Proof
variable (read : rooms.Read)
theorem sealing_few : read.sealing.asExperimentStep.QueryBound 1160 := by
  have few i := (Final.Proof.taken ⟨rooms.setup i, _, _, read.read i, [], [], [], [], [], [], [], none⟩).2.1
  exact FewAlg.queryBound (Q := Any) (Counted.step (few_le (few_mapM (c := 33) fun i _ => Counted.step (Final.Proof.keying_few ..) (fun _ _ => Counted.step (Final.Proof.batchUnder_few (by exact few i 2 (by decide)) _) (fun _ _ => Counted.done trivial) (by decide)) (by decide))
      (show _ ≤ 1056 by have := rooms.few; simp; omega)) (fun _ _ => Counted.step (Final.Proof.modelFraming_few ..) (fun _ _ => Counted.step (Final.Proof.guardFraming_few ..) (fun _ _ => Counted.step (Final.Proof.firstUnder_few (few 0 0 (by decide)) _)
    (fun _ _ => Counted.step (Final.Proof.firstUnder_few (few 0 1 (by decide)) _) (fun _ _ => Counted.done trivial) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
theorem sealing_tied (hash i) : let files := rooms.sealed (read.sealing.evaluate hash) i; (Tie.tie (read.texts i) files.schedules files.layout ((rooms.setup i).part (read.statement i)) (read.statement i) ((rooms.setup i).modelPart (read.statement i))).evaluate hash = true := by
  obtain ⟨a, b, c⟩ := read.same i; have y := Papers.once_kinds (rooms.alike i).programs (rooms.alike i).matrices; obtain ⟨⟨u, v, z⟩, -⟩ := rooms.alike i
  have first part (lt : part < 2) : firstUnder (read.texts 0) (rooms.files 0).schedules part = firstUnder (read.texts i) (rooms.files i).schedules part := by
    funext _; simp only [firstUnder, Tie.firstDigest, Tie.firstText, Tie.filesAt, Tie.reelsAt, a part lt]; rcases part with _ | _ | _
    exacts [by simp only [programsOf, tapesAt, keyedAt, u, y], by simp only [programsOf, tapesAt, keyedAt, v, y], by omega]
  have framing : guardFraming (rooms.files 0).schedules (rooms.files 0).layout = guardFraming (rooms.files i).schedules (rooms.files i).layout := by funext _; simp only [guardFraming, c]
  have framing' : modelFraming (rooms.files 0).schedules (rooms.files 0).layout = modelFraming (rooms.files i).schedules (rooms.files i).layout := by funext _; simp only [modelFraming, c]
  generalize e : read.sealing.evaluate hash = x
  simp only [Read.sealing, first 0 (by decide), first 1 (by decide), framing, framing', ← b.1, ← b.2, ← c, evaluate_bind, evaluate_pure, evaluate_mapM] at e
  subst e; simp only [sealed, PublicFiles.sealed, Seal.at]
  refine Final.Proof.tiePasses rfl rfl rfl rfl ?_ ?_ <;> dsimp only <;> rw [List.getD_eq_getElem _ _ (by simpa using i.is_le), List.getElem_map, List.getElem_finRange] <;> rfl
theorem sealing_picks (hash room) : ∃ picked : Picked, picked.setup = rooms.setup room ∧ picked.seal = (read.sealing.evaluate hash).at room ∧ picked.texts = read.texts room ∧ picked.statement = read.statement room :=
  let x := read.sealing.evaluate hash
  ⟨⟨rooms.setup room, _, _, read.read room, x.frame, x.safeguardFrame, x.oneTime, x.safeguardOneTime, x.batch room, x.states room, x.indexFrame room, x.onceFrames⟩, rfl, rfl, rfl, rfl⟩
end Proof
end KL.Final.Rooms
