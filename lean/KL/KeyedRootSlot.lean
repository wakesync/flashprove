-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootSlot.lean: KL/KeyedKitsSlot for services whose start shows more files. -/
import KL.KeyedKitsSlot
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Prob Later Star
variable {Report Tail X : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail) (first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness)
  (more : (∀ i, (S.node i).T.Randomness) → RandomizedOracleAlgorithm X) (k : ℕ)
/-- Joint.program with bit checks of the first slots. -/
def Joint.programSome : Program ((nodes S.node).also X) (Option (List Bool × List ℕ)) (Option (List Report)) := Kits.before (Joint.turns S X)
  { Joint.copies (more ∘ Joint.draws S first) with part := (Program.all (I := Ride.Linked Unit Report) fun e => (S.life e).programSome k (S.life e).any).part }
/-- **The simulator of Joint.program, which opens the first slots alone.** It reads no other report. -/
def Joint.firstSlotsSimulator : ServiceSimulator ((nodes S.node).also X) (Option (List Bool × List ℕ)) (Option (List Report)) := (Joint.programSome S first more k).simulator.extend (same _).remembering
namespace OwnSlot
/-- More files at the start. -/
def Trim.also {I : Interface} {A B : Type} {P : Program I A B} {part cut less most} (g : Trim P part cut less most) (start) : Trim (I := I.also X) { P with start } part cut less most :=
  ⟨g.Ahead, g.shut, g.more, g.laid, g.batch, g.part⟩
/-- **A bit check of the first slots tells their reports alone**, whatever files the start adds. -/
theorem hidesJoint {most} (small : ∀ e m, ((S.life e).Q m).slots ≤ most) {s leak limits ε} (zk : ZeroKnowledgeBy ((Joint.program S first more).simulator.extend (same _).remembering) s leak limits ε) :
    ZeroKnowledgeBy (Joint.firstSlotsSimulator S first more k) (s.trimming (firstSlots k)) (trimmedLeak (Option.map (·.take k)) leak) limits (ε + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  let g := Trim.before (Joint.turns S X) ((Trim.all (I := Ride.Linked Unit Report) (fun e => life (S.life e) k (S.life e).any (small e)) S.toKits.program.start).also (Joint.copies (more ∘ Joint.draws S first)).start)
  refine trimmed hit_rare _ zk (fun n le => g.world ?_ leak n _ (Nat.mul_le_mul_right _ le)) (remembering_consistent _ _ _ _)
  refine (?_ : Ends (Joint.program S first more).start fun y => g.Ahead [] y.2.2 y.2.2 ∧ g.shut y.2.2 = 0) _
  refine Ends.bind (P := fun s => ∀ e, (s.2.2.1 e).2.2.2.2 = []) ((Ends.any _).bind fun _ _ => (Ends.any _).bind fun _ _ => .done fun _ => rfl) fun s u => ?_
  refine (Ends.any _).bind fun y _ => .done ⟨⟨rfl, rfl, fun e => ⟨rfl, fun _ _ => rfl, ?_⟩⟩, ?_⟩
  · exact congrArg (_, _, ·) (by rw [u e]; rfl)
  · show ∑ e, Node.shut (s.2.2.1 e).2.2 = 0
    exact Finset.sum_eq_zero fun e _ => congrArg (List.countP _) (u e)
end OwnSlot
end FlashProve.Compiler
