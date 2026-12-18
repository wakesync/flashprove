-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceAlike.lean: nothing is learned beyond the lists, under keys for batches and one-time files. -/
import KL.FinalKeyedShown
import KL.FinalShapesKits
import KL.FinalOnceDrawn
import KL.FinalOnceRooms
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open StatementLanguage (Learned Statement)
open scoped ENNReal
namespace Once
variable {setup : Setup} (formed : setup.FormedOnce) (provider : Provider setup)
include formed
section
variable {safeguard safeguard' : setup.Safeguard} {weights weights' : setup.Weights} (routine : Routine setup provider.plans safeguard weights)
  (other : Provider setup) (alike : other.plans = provider.plans) (routine' : Routine setup other.plans safeguard' weights')
include alike
/-- **Under a key, at equal leaks secrets look alike**, across providers and routines on the same plans. -/
theorem lookAlike [Lifetime] : let error := keyedHidingError setup + keyedHidingError setup
    LookAlike (provider.onceService routine) (other.onceService routine') (provider.clientLeak weights) (other.clientLeak weights') { provider.limits with parts := 0 } error ∧
    LookAlike (provider.onceService routine) (other.onceService routine') (provider.leakWithBits safeguard weights) (other.leakWithBits safeguard' weights') provider.limits error ∧
    ∀ budget, provider.Renews budget → let service := provider.onceServiceWithLinks routine budget; let service' := other.onceServiceWithLinks routine' budget
      LookAlike service service' (provider.leakWithLinks safeguard weights) (other.leakWithLinks safeguard' weights') provider.limitsWithLinks (keyedHidingErrorWithLinks setup + keyedHidingErrorWithLinks setup) ∧
      LookAlike service service' (provider.clientLeakWithLinks weights) (other.clientLeakWithLinks weights') { provider.limitsWithLinks with parts := 0 } (keyedHidingErrorWithLinks setup + keyedHidingErrorWithLinks setup) := by
  have a := zeroKnowledge formed provider provider rfl _ _ routine; have b := zeroKnowledge formed provider other alike.symm _ _ routine'
  cases other; cases alike
  exact ⟨a.1.1.lookAlike b.1.1, a.1.2.lookAlike b.1.2, fun n k => ⟨(a.2 n k).1.lookAlike (b.2 n k).1, (a.2 n k).2.lookAlike (b.2 n k).2⟩⟩
end
variable {safeguard : setup.Safeguard} {weights : setup.Weights} (routine : Routine setup provider.plans safeguard weights)
/-- **Nothing is learned beyond the lists**, between any two providers on the same plans. -/
theorem listsAreComplete [Lifetime] {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) : ∃ statement : Statement, text = Says.printed statement ∧
    Says.Legible statement ∧ 
    ∀ other : Provider setup, other.plans = provider.plans → ∀ safeguard' weights' (routine' : Routine setup other.plans safeguard' weights'), let error := keyedHidingError setup + keyedHidingError setup
    let Alike (words : List Learned) limits := AlikeWhere (provider.onceService routine) (other.onceService routine')
      (fun batch => words.map (provider.told safeguard weights batch)) (fun batch => words.map (other.told safeguard' weights' batch)) limits error
    Alike statement.clientLearns { provider.limits with parts := 0 } ∧ Alike (statement.clientLearns ++ statement.bitsShown) provider.limits ∧
    let told (words : List Learned) (provider : Provider setup) safeguard weights (batch : VerifiableInference.Batch (Option setup.Places)) :=
      (batch.corrupted, batch.mode.map fun places => words.map (provider.told safeguard weights ⟨places, batch.members⟩))
    ∀ budget, provider.Renews budget →
      let Alike words limits := AlikeWhere (provider.onceServiceWithLinks routine budget) (other.onceServiceWithLinks routine' budget)
        (told words provider safeguard weights) (told words other safeguard' weights') limits (keyedHidingErrorWithLinks setup + keyedHidingErrorWithLinks setup)
      Alike statement.clientLearns { provider.limitsWithLinks with parts := 0 } ∧ Alike (statement.clientLearns ++ statement.bitsShown) provider.limitsWithLinks := by
  obtain ⟨S, s, c, u⟩ := Final.Proof.lists read
  refine ⟨S, s.1, s.2, fun other e g w r' => ?_⟩; intro _ _; have k := lookAlike formed provider routine other e r'
  have client (b b') (h : ∀ x ∈ S.clientLearns, provider.told safeguard weights b x = other.told g w b' x) : b.mode = b'.mode ∧ b.corrupted = b'.corrupted ∧ provider.scores weights b = other.scores w b' ∧ Provider.numbers b = Provider.numbers b' := by
    replace h x m := h x (c m); refine ⟨?_, Told.requests.inj (h .ownRequests (.head _)), Told.scores.inj (h .ownScores (.tail _ (.head _))), Told.numbers.inj (h .orderInBatch (.tail _ (.tail _ (.head _))))⟩
    by_cases y : setup.shared → setup.schedules.spans = 0; swap
    · obtain ⟨y, n⟩ := Classical.not_imp.1 y; rw [read.kind] at y
      exact Told.places.inj (h .otherLengthClasses (List.mem_append_left _ (List.mem_append_right _ (by rw [if_neg (by simp_all)]; exact .head _))))
    · exact Final.Proof.onePlace y ..
  have both (b b') (h : (S.clientLearns ++ S.bitsShown).map (provider.told safeguard weights b) = (S.clientLearns ++ S.bitsShown).map (other.told g w b')) := have h := List.map_inj_left.1 h
    And.intro (client b b' fun _ m => h _ (List.mem_append_left _ m)) ((Final.Proof.shown_eq ..).trans ((congrArg _ (Final.Proof.sameShown u fun x m k => by have := h x (List.mem_append_right _ m); cases x <;> first | exact this | cases k)).trans (Final.Proof.shown_eq ..).symm))
  refine ⟨Final.Proof.alikeWhere k.1 fun b b' h => ?_, Final.Proof.alikeWhere k.2.1 fun b b' h => ?_, fun n r => ⟨Final.Proof.alikeWhere (k.2.2 n r).2 fun ⟨m, l⟩ ⟨m', l'⟩ h => ?_, Final.Proof.alikeWhere (k.2.2 n r).1 fun ⟨m, l⟩ ⟨m', l'⟩ h => ?_⟩⟩
  · obtain ⟨a, x, y, z⟩ := client b b' (List.map_inj_left.1 h); rw [Provider.clientLeak, Provider.clientLeak, y, z]; exact Prod.ext a (Prod.ext x rfl)
  · obtain ⟨⟨a, x, y, z⟩, v⟩ := both b b' h; rw [Provider.leakWithBits, Provider.leakWithBits, y, z, v]; exact Prod.ext a (Prod.ext x rfl)
  all_goals obtain ⟨x, h⟩ := Prod.mk.inj h; cases m <;> cases m' <;> simp only [Option.map, Option.some.injEq, reduceCtorEq] at h
  · simp only [Provider.clientLeakWithLinks, x]; rfl
  · obtain ⟨a, -, y, z⟩ := client _ _ (List.map_inj_left.1 h); cases a; simp only [Provider.scores, Provider.numbers, VerifiableInference.Batch.corrupted] at x y z
    simp only [Provider.clientLeakWithLinks, Option.isSome_some, if_true, Provider.scores, Provider.numbers, VerifiableInference.Batch.corrupted, y, z]; rw [x]
  · simp only [Provider.leakWithLinks, x]
  obtain ⟨⟨a, -, y, z⟩, v⟩ := both _ _ h; cases a; simp only [Provider.scores, Provider.numbers, VerifiableInference.Batch.corrupted] at x y z v
  simp only [Provider.leakWithLinks, Provider.scores, Provider.numbers, VerifiableInference.Batch.corrupted, y, z, v]; rw [x]
end Once
end KL.Final
