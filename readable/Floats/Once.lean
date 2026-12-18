-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The one-time texts of a key in bf16 are sound, and have their provers. -/
import Floats.FormatStated
import Floats.DoorKey
import Direct.HonestFormatText
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Model
namespace Bfloat
variable [M : Bfloat] {file : ℕ}
abbrev stackKept := (oracles.map (·.2)).zip layout
theorem den_rows [Setting] {ω} : den ω stackKept (plainly stackKept) := List.forall₂_map_right_iff.2 <| List.forall₂_same.2 fun q m =>
  ⟨by show den _ _ _; twin, Kept.den_plain <| by
    have := (List.of_mem_zip m).2
    simp only [layout, layOracles, List.mem_map] at this; obtain ⟨_, ⟨_, -, rfl⟩, e⟩ := this; exact e ▸ rfl⟩
theorem twinned : OnceTwinned (modelProof file) stackFrame :=
  ⟨⟨rfl, rfl, rfl⟩, _, rfl, fun h z => ⟨_, stack_twin h (z rfl) (format_twin den_rows Format.floats.den)⟩⟩
/-- Tests on sizes. -/
def fitting : Bool := (fits kinds [] oracles ∧ guardFits) ∧ 2 ^ 15 ∣ M.rowLength ∧ M.terms.vocabulary = 2 ^ 18 ∧
  M.frame.width - 1 + 1 = volume channels
variable (ok : fitting)
include ok
theorem eight : M.cards = 8 := (of_decide_eq_true (of_decide_eq_true ok).1.2).2.1.1
theorem fit : Fit := ⟨(of_decide_eq_true ok).1.1, eight ok ▸ .trans (by decide) (of_decide_eq_true ok).2.1⟩
variable {W : Bf16.Whole} (frame : W.1 = M.frame)
include frame
section
variable {R : Direct.Values → Prop} (lines : W.ends.lines = M.terms.vocabulary) (same : ∀ w, R w ↔ W.Format (weightsIn w))
include lines same
theorem proves (rows : stackFrame.rows.sum ≠ 0) : ProvesOnce (modelProof file) stackFrame R := have c := eight ok
  (stack_proves c (.inr (of_decide_eq_true ok).2.1) fun k => ⟨_, format_twin den_rows Format.floats.den,
    fun _ _ _ _ _ fine index first => wp_toTheEnd (Format.states_floats (fit ok) frame lines) ⟨k.trans c.symm, rfl⟩ fine index first
      ⟨rfl, Nat.two_pow_pos 20, four_pos, Nat.mul_ne_zero (c.trans_ne (by decide)) rows⟩ (Nat.sub_le ..)⟩).mono fun w => (same w).2
theorem proved {x} (of : x.InFloats M) : OnceProved (modelProof x.modelFile) (.commit x false) stackFrame R := have c := eight ok
  stack_proved c (.inr (of_decide_eq_true ok).2.1) fun k => ⟨_, ⟨format_twin den_rows Format.floats.den, .floats of⟩,
    fun _ _ _ _ _ sure holds p z => hp_proveFormat (Format.states_floats (fit ok) frame lines) ⟨k.trans c.symm, rfl⟩ sure holds
      (fun h u => (same _).1 (p h u)) ⟨z.1, z.2.1, z.2.2.1, z.2.2.2 ▸ four_pos⟩⟩
end
variable {K : Key} {N L more d text} (c : K.ExactConstant N L W more d text) (terms : K.terms = M.terms)
include c terms
theorem ends_match : Matches W.ends := by
  obtain ⟨-, -, v, wide⟩ := of_decide_eq_true ok; have e := c.ok.2.2.2.trans terms
  have k : Roll.Lone (K.slim N).unfed L W (K.sizesOf N L) := by cases more <;> exact c.1.1.lone
  refine ⟨?_, congrArg (·.layers + 1) frame, (congrArg (·.width - 1 + 1) frame).trans wide, ((congrArg (·.vocabulary) e).trans v).trans ?_,
    congrArg (·.test.patterns) e, congrArg (·.toManner) e, congrArg (·.vocabulary) e⟩
  · show W.B.cards = 8; rw [c.ok.2.1, Key.sizesOf]; split; swap; · rfl
    have := k.whole; revert this; unfold unshared; cases L.lineup <;> rintro ⟨⟩; rfl
  · show _ = M.cards * volume (cutLines _ M.cards _).tail; rw [eight ok]; decide +kernel
/-- **Both commit proofs.** -/
theorem once_both {x} (of : x.InFloats M) (laid : L.toLayout = laidOut kinds [] oracles) : let R := K.exactMeant N L more; let file := x.modelFile; let file' := x.guardFile
    (stackFrame.rows.sum ≠ 0 ∧ guardFrame.rows.sum ≠ 0 →
      ProvesOnce (modelProof file) stackFrame R.Format ∧ ProvesOnce (guardProof file') guardFrame R.Shaped) ∧
    OnceProved (modelProof file) (.commit x false) stackFrame R.Format ∧ OnceProved (guardProof file') (.commit x true) guardFrame R.Shaped := by
  obtain ⟨⟨-, g⟩, -, v, -⟩ := of_decide_eq_true ok; have v : 0 < M.terms.vocabulary := v ▸ Nat.two_pow_pos 18
  have m := ends_match ok frame c terms; obtain ⟨a, s⟩ := c.stated laid g m
  exact ⟨fun rows => ⟨proves ok frame m.vocabulary a rows.1, (guard_proves g v rows.2).mono fun w => (s w).2⟩, proved ok frame m.vocabulary a of,
    commit_proved ⟨eight ok, eight ok⟩ (fun w => (s w).1) ⟨.cons guardRows.den .nil, _, ⟨guardFormat.den, .floatsGuard (.inl of)⟩, states_guard g v⟩⟩
end Bfloat
end Readable
