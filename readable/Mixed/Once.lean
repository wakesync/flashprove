-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The model's commit proof is sound, and has its prover. -/
import Mixed.VacantStated
import Mixed.HonestVacant
import Mixed.FormatStated
noncomputable section
namespace Readable.Mixed
open KL KL.Klv KL.Bridge Direct Model Bfloat Format
variable [M : Mixed] {file : ℕ}
theorem den_rows [Setting] {ω} : den ω stackKept (plainly stackKept) := List.forall₂_map_right_iff.2 <| List.forall₂_same.2 fun q m =>
  ⟨by show den _ _ _; twin, Kept.den_plain <| by
    have := (List.of_mem_zip m).2
    simp only [Bfloat.layout, layOracles, List.mem_map] at this; obtain ⟨_, ⟨_, -, rfl⟩, e⟩ := this; exact e ▸ rfl⟩
theorem den_proof [Setting] : den .bare (proveFormat (stackFrame oracles) stackKept mixed joinVacancies)
    (proveFormat.V (stackFrame oracles) (plainly stackKept) mixed.V joinVacancies.V) :=
  den_app (den_app (den_app (den_app proveFormat.den (den_refl ..)) den_rows) mixed.den) joinVacancies.den
theorem twinned : OnceTwinned (modelProof file) (stackFrame oracles) := ⟨⟨rfl, rfl, rfl⟩, _, rfl, fun h z => ⟨_, stack_twin h (z rfl) den_proof⟩⟩
variable {Y : Bf16.Whole} (fit : Fit) (ok : Bfloat.supported) (lines : (framed Y).ends.lines = M.terms.vocabulary) (long : 2 ^ 15 ∣ M.rowLength)
include fit ok lines
theorem states_lodged [Setting] : StatesVacating (stackFrame oracles) stackKept mixed.V (Housing (framed Y) <| weightsIn ·) (Vacated <| weightsIn ·) := by
  have f := fitted fit.1
  refine (states_named (by rw [List.flatMap_def, mixRows_fst]; simpa [outline, Function.comp_def] using f.all.nodup_iff.1 f.nodup)
    (fun q m x u a k => (bare_stock q (.tail _ m) x u a k).2) fun _ _ _ _ N => (makes_mixed fit N lines).mono fun _ => And.right).mono
    fun _ ⟨a, _, N⟩ => ⟨a, lodged fit N ok⟩
include long
theorem once_proves (rows : (stackFrame oracles).rows.sum ≠ 0) :
    ProvesOnce (modelProof file) (stackFrame oracles) ((M.sizes.laid M.frame).Format (framed Y) <| weightsIn ·) :=
  have c : M.cards = 8 := by have := of_decide_eq_true ok; simp_all
  (stack_proves c (.inr long) fun k => ⟨_, den_proof, fun _ _ _ _ _ fine index first =>
    wp_vacantToTheEnd (states_lodged fit ok lines) ⟨k.trans c.symm, rfl⟩ fine index first
      ⟨rfl, Nat.two_pow_pos 20, four_pos, Nat.mul_ne_zero (c.trans_ne (by decide)) rows⟩ (Nat.sub_le ..)⟩).mono fun _ => (format_iff ok).2
theorem once_proved {x} (of : x.IsHybrid M) : OnceProved (modelProof x.modelFile) (.commit x false) (stackFrame oracles) ((M.sizes.laid M.frame).Format (framed Y) <| weightsIn ·) :=
  have c : M.cards = 8 := by have := of_decide_eq_true ok; simp_all
  funext (fun w => propext (format_iff (X := framed Y) (T := weightsIn w) ok).symm) ▸
    stack_proved c (.inr long) fun k => ⟨_, ⟨den_proof, .mixed of rfl⟩, delivers_vacant (states_lodged fit ok lines) ⟨k.trans c.symm, rfl⟩ four_pos⟩
end Readable.Mixed
