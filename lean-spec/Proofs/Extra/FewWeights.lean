-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Bridge
import Proofs.Goals.FewWeights

/-! The error of the sample bounds the size of the committed matrix. -/

noncomputable section
open scoped Classical
namespace Proofs.Extra
open Statements Proofs.Core

theorem entries_of {rows : ℕ} {C : KL.Code} (j : C.johnson) (e : KL.errSample rows C ≤ 1 / 2 ^ 128) : rows * C.len ≤ 2 ^ 125 := by
  have two := (KL.CodesKit.johnson_iff.1 j).2.1
  have one : 1 ≤ C.list := Nat.one_le_iff_ne_zero.2 fun z => by
    have := (FlashProve.Regime.johnson_le (L := 0) (Nat.sub_le ..) (KL.CodesKit.above j)).1 z.le
    have := Nat.mul_le_mul_right (C.n - C.e) (Nat.sub_le C.n C.e)
    simp only [sq, zero_mul, add_zero] at *; omega
  have k : rows * (C.list * C.len) ^ 2 * 2 ^ 128 ≤ (2 ^ 127) ^ 2 := by
    rw [KL.errSample, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at e
    exact_mod_cast e
  have l : C.len ≤ C.list * C.len := Nat.le_mul_of_pos_left _ one
  have m : rows * (C.len * 2) ≤ rows * (C.list * C.len) ^ 2 := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul l (two.trans l))
  rw [← Nat.mul_assoc] at m
  omega

theorem entries (V : ParsedVerifierDescription) : (V.contents 0).schedules.model.rows * (V.contents 0).schedules.model.code.len ≤ 2 ^ 125 := by
  have k := (KL.Final.Proof.checked (V.variant 0).accepted).1
  have a := (of_decide_eq_true ((of_decide_eq_true k.passes).1 false)).1 false
  have b := ((of_decide_eq_true k.count.1) false false false false false).1 _ (.head _)
  exact entries_of a ((le_max_left ..).trans b)

theorem secrets_few (S : CommitmentFormat) : Finite S.Secret ∧ (Nat.card S.Secret).size ≤ 128 * (S.rows * S.columns) + 1 := by
  have : NeZero modulus := ⟨Nat.succ_ne_zero _⟩
  have f : Finite (Matrix (Fin S.rows) (Fin S.columns) Scalar) := inferInstanceAs (Finite (_ → _ → _))
  refine ⟨inferInstance, Nat.size_le.2 ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt ?_)⟩
  have c : Nat.card (Matrix (Fin S.rows) (Fin S.columns) Scalar) = modulus ^ (S.rows * S.columns) := by
    show Nat.card (Fin S.rows → Fin S.columns → ZMod modulus) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm]
  rw [c]
  exact ((Nat.pow_le_pow_left (show modulus ≤ 2 ^ 128 by unfold modulus; omega) _).trans_eq (pow_mul ..).symm).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))

theorem _root_.Proved.weightsAreFew [KL.Final.Intake] : delta% Statements.Goal.weightsAreFew := by
  intro pp
  obtain ⟨V, chose, -⟩ := reads pp
  show Finite (flashProveTranslator.translate pp.description).iop.Weights ∧ (Nat.card (flashProveTranslator.translate pp.description).iop.Weights).size ≤ _
  rw [show flashProveTranslator.translate pp.description = bare _ V from chose.bare]
  obtain ⟨f, k⟩ := secrets_few (formatOf (V.contents 0).schedules false V.IsWeights)
  have e := entries V
  have l : (formatOf (V.contents 0).schedules false V.IsWeights).rows * (formatOf (V.contents 0).schedules false V.IsWeights).columns ≤ _ :=
    (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)).trans e
  exact ⟨f, k.trans (by omega)⟩

end Proofs.Extra
