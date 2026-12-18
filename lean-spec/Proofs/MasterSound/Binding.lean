-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Formats.FormatTheorems
import Proofs.Iop.Binding
import Proofs.MasterSound.Matrices

open scoped Proofs.Conditions

/-! Master commitments bind, with the extractor of their format. -/

noncomputable section
open scoped ENNReal
namespace Proofs.MasterSound
open Statements Proofs.Games
variable {files : ParsedVerifierDescription}

theorem equalityError_eq : equalityError = KL.twinError := funext fun n => by
  have two : ((2 : ℝ≥0∞) ^ 124)⁻¹ = 2 * (2 ^ 125)⁻¹ := by
    rw [pow_succ (2 : ℝ≥0∞) 124, ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  simp only [equalityError, KL.twinError, show KL.stringError = 1 / 2 ^ 124 by rw [← KL.up_strung]; simp [KL.up, KL.strung], FlashProve.Compiler.collisionError, div_eq_mul_inv, two]; push_cast; ring

theorem Lists.reads {M h} (l : Lists M h) {W : Type} {e : KL.Bond.Reader W} {value} (k : KL.Bond.Reads e value h h.shape)
    {C log w} (mem : w ∈ e C log) {matrix : M.Secret} (same : arrayOf matrix = value w) : masterExtractor M C log = .some matrix := by
  obtain ⟨x, a, b⟩ := k C log w mem
  obtain ⟨found, c, d⟩ := l.extracts a
  exact c.trans (congrArg _ (Proofs.Setup.arrayOf_injective (d.trans (same.trans (b.trans (KL.Bond.rows_clip a))).symm)))

theorem master_binds (E : SameWeightsVerifierDescription files) : BindsWith E.commit (masterExtractor _) fixedBindingError := by
  have z := sizes E
  have calls := (KL.Bond.Root.vouched (KL.Final.Proof.owed (files.rooms.setup 0)) E.accepted).2.1
  have few := Proofs.Iop.commit_calls ((papers E).guarded (meaning E))
  have wide (q) : FlashProve.Compiler.collisionError (q + ((papers E).guarded (meaning E)).calls) + 1 / 2 ^ 250 ≤ fixedBindingError q := by
    unfold FlashProve.Compiler.collisionError fixedBindingError; dsimp only; gcongr <;> exact calls.trans (by norm_num)
  have reads := KL.Bond.reads (papers E) (meaning E) ((papers E).guarded (meaning E)).bareKinds id
  · let equiv := Proofs.Setup.safeguardEquivOf (papers E) z fun _ => True
    have binds := Proofs.Iop.safeguard_binds (S := (papers E).guarded (meaning E)) (passes E) rfl (safeguard_eq E _) equiv (fun _ => rfl) few.2
    refine bindsWith_iff_rare.2 (((bindsWith_iff_rare.1 binds).weaken wide).mono (fun o => (⟨o.1, trivial⟩, o.2)) ?_)
    refine fun h C log o bad => ⟨bad.1, mt (fun found => ?_) bad.2⟩
    obtain ⟨w, mem, same⟩ := Option.map_eq_some_iff.1 found
    exact (lists E).reads reads.2 mem (congrArg Subtype.val (equiv.symm_apply_eq.1 same)).symm

theorem own_rows (files : ParsedVerifierDescription) :
    KL.Bond.Reads files.extractor (arrayOf ·.1) (files.contents 0).schedules.model (files.contents 0).schedules.model.shape := fun c l _ found => by
  obtain ⟨w, mem, rfl⟩ := Option.map_eq_some_iff.1 found
  let M := { (files.rooms.setup 0).meaning with Format := files.IsWeights }
  obtain ⟨x, a, b⟩ := (KL.Bond.reads (files.contents 0).schedules M ((files.contents 0).schedules.guarded M).bareKinds id).1 c l w mem
  exact ⟨x, a, (congrArg Subtype.val (files.arraysEquiv.apply_symm_apply w)).trans b⟩

/-- The files' own extractor reads what the extractor of their format does. -/
theorem own_agrees (files : ParsedVerifierDescription) (C log) :
    ∀ w ∈ files.extractor C log, ∃ matrix ∈ masterExtractor _ C log, @MasterComparison.Agrees files none (arrayOf w.1) matrix := by
  intro w mem
  obtain ⟨x, a, b⟩ := own_rows files C log w mem
  obtain ⟨matrix, c, d⟩ := (lists_told (files := files) none).extracts a
  exact ⟨matrix, c, agrees_of_weighs none (b.trans ((KL.Bond.rows_clip a).trans d.symm))⟩

end Proofs.MasterSound
