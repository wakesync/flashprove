-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedFrames.lean: what klv seal's yes gives, and what the commitments fix on sealed files. -/
import KL.FinalOnceEntry
import KL.FinalKeptAs
namespace KL.Final
open KL.Klv KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
/-- klv seal took the seals for the file that klv keep made of this setup. -/
def Setup.SealedAllAs (setup : Setup) (build : String) : Prop := ∃ kept sealed out, setup.KeptAs build kept ∧ Entry.sealingAll build (blake false kept) kept sealed = some out
theorem Setup.SealedAllAs.formed {setup : Setup} {build} (h : setup.SealedAllAs build) : setup.FormedOnce ∧ setup.Unlisted ∧ setup.schedules.describe.length = 128 := by
  obtain ⟨kept, sealed, out, ⟨_, texts, _, _, read, keeps⟩, seals⟩ := h
  obtain ⟨path, read', beside, R, ready, r, -⟩ := Proof.kept_ready keeps
  obtain ⟨-, k, a, k', s, -⟩ := Entry.sealingAll_some seals
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (r.symm.trans a)
  have e := Proof.sameSetup (b := ⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, Proof.listed _ read'.listed.1⟩) read read' beside
  have tied : Bridge.firstTied texts setup.schedules := by simpa [Entry.hashed, told, dbgTrace] using read.listed.2
  have long := (of_decide_eq_true (Bool.and_eq_true_iff.1 tied).2).1
  subst e
  have f := Once.Proof.formed ready (Once.Proof.batch_fits s) (all_formed s)
  exact ⟨f.1, f.2, (List.cons.inj (List.cons.inj (List.cons.inj long).2).2).1⟩
/-- The same, or the test of the batch's seal alone passed. -/
def Setup.SealedAs (setup : Setup) (build : String) : Prop := setup.SealedAllAs build ∨ ∃ kept sealed out, setup.KeptAs build kept ∧ Entry.sealing build (blake false kept) kept sealed = some out
theorem Setup.SealedAs.named {setup : Setup} {build} (h : setup.SealedAs build) : Bridge.indexTied setup.schedules := by
  obtain ⟨_, _, _, ⟨_, _, _, _, read, -⟩, -⟩ | ⟨_, _, _, ⟨_, _, _, _, read, -⟩, -⟩ := h <;> exact read.named
theorem Setup.SealedAs.formed {setup : Setup} {build} (h : setup.SealedAs build) : setup.Formed ∧ setup.Unlisted ∧ setup.schedules.describe.length = 128 := by
  obtain h | ⟨kept, sealed, out, ⟨_, texts, _, _, read, keeps⟩, seals⟩ := h; · exact h.formed.imp_left (·.1)
  obtain ⟨path, read', beside, R, ready, r, -⟩ := Proof.kept_ready keeps
  obtain ⟨-, k, a, k', s, -⟩ := Entry.sealing_some seals
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (r.symm.trans a)
  obtain ⟨_, _, _, -, fit, -⟩ := sealed_some s
  have e := Proof.sameSetup (b := ⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, Proof.listed _ read'.listed.1⟩) read read' beside
  have tied : Bridge.firstTied texts setup.schedules := by simpa [Entry.hashed, told, dbgTrace] using read.listed.2
  have long := (of_decide_eq_true (Bool.and_eq_true_iff.1 tied).2).1
  subst e
  exact ⟨Keyed.Proof.formed ready (checks := fun b => (pick R.batch b).checks.filter (!·.shared path.schedules.pair.config)) (fun _ => List.Subset.refl _) fit, .of_fit ready fit, (List.cons.inj (List.cons.inj (List.cons.inj long).2).2).1⟩
end KL.Final
