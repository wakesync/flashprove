-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysTaggedProof.lean: the proofs on KL/KeysTagged. -/
import KL.KeysTagged
import KL.KeysLinkProof
noncomputable section
namespace KL.Final.Sets.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets)
variable (formed : ∀ kit, (sets kit).Formed)
include formed
theorem lendTagged : keeper.taggedLinks.Lend := Band.linksOf_lend (taggedSteady keeper formed) (fun k => (Keyed.Proof.steady (formed k) (keeper.staff k)).2) keeper.one.sameOnce (fun k w => w.2 k) keeper.deaf keeper.one.unfed
theorem firmTagged {once} (le : 2 ^ 48 ≤ once) : (keeper.tagged.model.Firm (2 ^ 24) once (1 / 2 ^ 180) ∧ ∀ k, (keeper.tagged.guard k).Firm (2 ^ 24) once (1 / 2 ^ 180)) ∧ keeper.taggedLinks.Firm (2 ^ 24) once (1 / 2 ^ 180) :=
  ⟨taggedFirm keeper le, Band.linksOf_firm (fun k => (Keyed.Proof.steady (formed k) (keeper.staff k)).2) fun k => (Rooms.Proof.steady (keeper.staff k)).2.2.2.trans le⟩
def goodTagged (renews : keeper.Renews budget) : (keeper.taggedLinks.keys (taggedFitting keeper safeguards weights) fun k => (keeper.tagged.C k).shade).Good budget (weights, safeguards) ⟨keeper.opens, budget.batches, budget.links * keeper.reads, 1 / 2 ^ 180, 1 / 2 ^ 381⟩
    ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ (2 ^ 54) keeper.reads :=
  have idle := (keeper.one.one.idle keeper.staff).choose_spec
  have firm := firmTagged keeper formed (show 2 ^ 48 ≤ 2 ^ 52 by norm_num)
  have each k := (of_decide_eq_true (Rooms.Proof.steady (keeper.staff k)).2.1).2
  have most k : (keeper.staff k).links.opens ≤ keeper.reads := Finset.le_sup (f := fun kit => (keeper.staff kit).links.opens) (Finset.mem_univ k)
  have wide : 2 ^ 24 + 2 ≤ 2 ^ 26 := by norm_num
  { keys := (taggedLends keeper formed).good (admits := taggedFitting keeper safeguards weights) (taggedSteady keeper formed) firm.1 (weights, safeguards)
      (fun k m => ⟨fun _ => Troupe.Fits.met, fun s => ((Keyed.Proof.fits (formed k) (keeper.staff k) ..).2 (idle k s ⟨m.1, m.2.1⟩ [] (.inl rfl))).met⟩)
      ⟨fun k => Finset.le_sup (f := fun kit => ((keeper.staff kit).planned 0).opens) (Finset.mem_univ k), (renews.2 0).1, fun k => (renews.2 k).1⟩ (show 2 ^ 24 + 2 ^ 24 + 2 ≤ 2 ^ 26 by norm_num) (effort_le keeper)
      ((band_pieces keeper.staff keeper.blank fun kit => (keeper.staff kit).tables.blank).trans (by have := renews.1; omega)) fun k => ⟨(keeper.staff k).someTagged⟩
    model := firm.1.1.renewal firm.2.1 wide ⟨(renews.2 0).1, (renews.2 0).1⟩ (renews.2 0).2 ((each 0 false).1.trans (most 0)) (each 0 false).2
    guard k := (firm.1.2 k).renewal (firm.2.2 k) wide ⟨(renews.2 k).1, (renews.2 k).1⟩ (renews.2 k).2 ((each k true).1.trans (most k)) (each k true).2
    room := ⟨le_rfl, le_rfl⟩ }
end KL.Final.Sets.Proof
