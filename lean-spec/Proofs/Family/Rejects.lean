-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Rejecting
import Proofs.Family.PlainChecked
import Proofs.Family.SlotsSay

/-! What holds of protocols that reject. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Rejects
open Statements Proofs.Family

theorem never {a : RandomizedAlgorithm Prop} {ε} (k : ∀ h, ∀ x ∈ (a.run h).support, ¬x) : Prob a {won | won} ≤ ε :=
  le_of_eq_of_le ((MeasureTheory.lintegral_congr fun h => (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 (k h))).trans MeasureTheory.lintegral_zero) zero_le
/-- Opens a run into its steps. -/
macro "steps" "at" m:ident : tactic => `(tactic| simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at $m:ident)
theorem rarely {R} {A : PreprocessingArgument R} {X : A.Extractor} {ε Answer check Wrong} (no : ∀ h k C C' a, (check k C C' a).evaluate h ≠ true) : X.RarelyFooled (Answer := Answer) ε check Wrong :=
  fun _ _ _ => never fun h x m => by
    steps at m; obtain ⟨⟨_ | ⟨k, ⟨C, C'⟩, p⟩, Q⟩, -, m⟩ := m <;> steps at m; · exact m ▸ id
    obtain ⟨a, -, _, rfl, rfl⟩ := m; exact fun w => no _ _ _ _ _ w.1
theorem repeatedly {C M R} {check : C → M → DeterministicAlgorithm R} {Wrong ε} (no : C → M → False) : RarelyFooledRepeatedly check Wrong ε :=
  fun _ _ _ _ => never fun h x m => by steps at m; obtain ⟨⟨⟨c, a⟩, Q⟩, -, l, -, rfl⟩ := m; exact fun ⟨x, _⟩ => no c x.1
theorem binds {Randomness Value commit value E ε} : BindsTo (Secret := Empty) (Randomness := Randomness) (Value := Value) commit value E ε :=
  fun _ _ _ => never fun h x m => by steps at m; obtain ⟨_, -, ⟨⟨⟩, _⟩, -⟩ := m
theorem stable {α} {x : α} {δ} : IsStable (fun _ _ => x) δ := fun _ _ _ =>
  le_of_eq_of_le ((MeasureTheory.lintegral_congr fun h => (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 (by rintro ⟨_, _⟩ - ⟨_, _, _, _, k⟩; exact k rfl))).trans MeasureTheory.lintegral_zero) zero_le

section
variable {h : Hash} {g l : Bool} {C : Commitment}
abbrev code : Encoding Empty := HolographicProtocol.rejecting.weights
theorem string {s key π x} : Check.at h (code.checkString g l s key C π) ≠ some x := fun e => by
  simp only [Encoding.checkString, Encoding.readProof, Reading.at_whole, FlashProve.Compiler.finished, Reading.at_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, ⟨_, ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, e, -⟩, -⟩, -⟩ := e
  cases l <;> cases e
theorem verify {d key cm π} : (code.verify g l d key cm π).evaluate h ≠ true := fun e => by
  obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 ((Steps.decides_iff _).1 e)
  simp only [Check.at_bind, Option.bind_eq_some_iff] at e
  obtain ⟨_, -, _, e, -⟩ := e; exact string e
theorem passes {d x} : (code.passes g d C x).evaluate h ≠ true := fun e => by
  simp only [Encoding.passes, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true] at e; exact verify e.2
end

variable {claim : ProtocolClaim}
/-- A simulator for no prover. -/
def idle {K Pub I Pf : Type} (a : Pub) (b : Pf) : StatefulSimulator K Pub I Pf := ⟨Unit, fun _ => pure (a, ()), fun _ _ => none, fun _ _ => pure (b, ())⟩
abbrev nothing : Publication := ((fun _ => false), .empty)
theorem sound {E E'} : Family.Sound (.rejecting claim) E E' :=
  ⟨⟨⟨rarely fun _ _ _ _ _ => verify, rarely fun _ _ _ _ _ => verify, rarely fun _ _ _ _ a => a.2.1.elim, rarely fun _ _ _ _ a => a.2.1.elim⟩, rarely fun _ _ _ _ a => a.2.1.elim,
    rarely fun _ _ _ _ _ => passes, rarely fun _ _ _ _ _ => passes⟩, binds, binds⟩
theorem forms : (ExplicitProtocol.rejecting claim).FormsBatches ⟨0, fun _ => ⟨0, 0, 0, 0, 0, 0, none, 0, none, none⟩⟩ := ⟨fun _ => ⟨nofun, nofun⟩, ⟨nofun, nofun, nofun, nofun⟩, nofun⟩
theorem oneOfFew {E} : Slots.OutputsAreOneOfFew (.rejecting claim) E := fun _ _ _ _ _ _ => never fun h x m => by
  steps at m; obtain ⟨_, -, _, -, _, -, rfl⟩ := m; rintro ⟨_, ⟨⟨⟨⟩, _⟩, _⟩, _⟩
theorem fewWeights : Slots.WeightsAreFew (.rejecting claim) := ⟨inferInstanceAs (Finite Empty), (congrArg Nat.size (Nat.card_of_isEmpty (α := Empty))).trans_le (Nat.zero_le _)⟩
theorem bound : Slots.RequestsAreWellFormedAndBound (.rejecting claim) := ⟨⟨_, forms, fun _ _ _ _ π => π.1.elim⟩, fun _ _ => never fun h x m => by
  steps at m; obtain ⟨⟨_, ⟨⟨⟩, _⟩, _⟩, -⟩ := m⟩
theorem joins {E E'} : Slots.ChecksJoinByBatchDigest (.rejecting claim) E E' := fun _ _ _ _ => never fun h x m => by
  steps at m; obtain ⟨_, -, _, -, rfl⟩ := m; rintro ⟨_, ⟨⟨⟩, _⟩, _⟩
end Proofs.Rejects
