-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowDenseFormat.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowDenseSeen
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 200000
set_option maxRecDepth 20000
namespace Allow.DenseEq
open Finset Function KL KL.Spec KL.Ints KL.Sized
open KL.Nemotron hiding Layer cell line
open KL.Llama (Dial turnBits pA cA member position)
open KL.Menu (Mask wide layers)
open Conditions (Everywhere HasBits Unsigned IsSingle NeuronsInRange innerOver productBound HasRadius activationPart ActivationFits SmallCoefficients NormTakes)
open Conditions.Dense (LayerInRange HeadFits AttentionFits NeuronsFit LengthsFit)
attribute [local instance] Menu.Depth.reach
variable [Menu.Depth] (W : Tensors)
theorem six {c : Cells} (s : Llama.suits c) : 6 ≤ c.cell := by
  simp only [Llama.suits, decide_eq_true_eq] at s
  have a := (s.1 35 (.head _)).1
  simp only [Ten.Soft.ok, decide_eq_true_eq] at a
  have b := a.1
  simp only [Ten.Soft.shaped, Llama.soft, Cells.ok, decide_eq_true_eq] at b
  exact b.1.1
theorem format_is (D : Dial) : (Menu.ints D).Format W = (@Sized.family _ D _).Format ((K D).seen W) := by
  simp only [Menu.ints, Menu.Family.inParts]
theorem tidy_is (D : Dial) {B} (p : Menu.parted (Menu.intsParts D) (@Sized.family _ D _) B) (T : (Menu.ints D).Tidy W) : (@Sized.family _ D _).Tidy ((K D).seen W) := by
  rw [Menu.ints] at T; exact Menu.tidy_seen p T
theorem small_is (P : Menu.Parts) (small : ∀ i k l, 2 * |W i k l| < prime) (i k l) : 2 * |P.seen W i k l| < prime :=
  Menu.Parts.small (K := P) (W := ofWeights W) (fun _ _ => small ..) ⟨.weight, i, k⟩ l
/-- **The Llama family's format is the plain condition** (KL/CondDense). The files' test (Menu.checked) has fits, suits and parted, and Menu.served has tame. -/
theorem format_own (c : Cells) {B} (fits : @Sized.fits _ ⟨some c⟩ _ B) (tame : @Sized.tame _ ⟨some c⟩ _) (suits : Llama.suits c)
    (parted : Menu.parted (Menu.intsParts ⟨some c⟩) (@Sized.family _ ⟨some c⟩ _) B) (T : (Menu.ints ⟨some c⟩).Tidy W) (small : ∀ i k l, 2 * |W i k l| < prime) :
    (Menu.ints ⟨some c⟩).Format W ↔ Own layers c ((K ⟨some c⟩).seen W) := by
  have sp : @Llama.spare _ ⟨some c⟩ = 512 * 2 ^ Reach.more * c.most := by
    show 16 * (Reach.spans : ℤ) * c.most = _; rcases Reach.is with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b] <;> norm_num
  have s : IsSpare c (@Llama.spare _ ⟨some c⟩) (@crest _ ⟨some c⟩) := by rw [sp]; exact spare_is c (six suits)
  have k := (of_decide_eq_true suits).1 35 (.head _)
  have range : 0 ≤ @crest _ ⟨some c⟩ ∧ @crest _ ⟨some c⟩ ≤ c.most := (Ten.Soft.weight_range k.1 k.2 le_rfl).1
  have pos : 0 ≤ @Llama.spare _ ⟨some c⟩ := by rw [sp]; exact mul_nonneg (by positivity) (range.1.trans range.2)
  have T' := tidy_is W _ parted T
  rw [format_is]
  have sm := small_is W (K ⟨some c⟩) small
  generalize (K ⟨some c⟩).seen W = w at T' sm ⊢
  exact ⟨own_of (d := ⟨some c⟩) fits tame rfl s T', own_to c s pos range.1 sm T'⟩
theorem format_iff (c : Cells) {B} (fits : @Sized.fits _ ⟨some c⟩ _ B) (tame : @Sized.tame _ ⟨some c⟩ _) (suits : Llama.suits c)
    (parted : Menu.parted (Menu.intsParts ⟨some c⟩) (@Sized.family _ ⟨some c⟩ _) B) (T : (Menu.ints ⟨some c⟩).Tidy W) (small : ∀ i k l, 2 * |W i k l| < prime) :
    (Menu.ints ⟨some c⟩).Format W ↔ Conditions.Dense.Allows layers c Menu.Depth.reach.long W := (format_own W c fits tame suits parted T small).trans (allows_iff ..)
end Allow.DenseEq
