-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.CountsEq
import Proofs.Formats.Planned
import Proofs.Long.Outputs
import Proofs.Prover.Related
import Proofs.Witnesses.Defs

open scoped Proofs.Conditions

/-! A site of the page as one of the implementation. -/

noncomputable section
namespace Proofs.Sites
open Statements HashCore.F128
open Proofs.Prover (srcBudget)
open Proofs.Witnesses (src)

theorem onWord_eq {I I' : KL.Index} (e : some (I.labels, I.carried, I.spare) = some (I'.labels, I'.carried, I'.spare)) : I.onWord = I'.onWord := by
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  simp only [KL.Index.onWord, e]

variable (S : CoService) (staff : S.verifierDescription.rooms.Staff)

abbrev srcSite : KL.Final.Site := ⟨S.verifierDescription.rooms, staff.asAsked, srcBudget S.bound⟩

def opens (g : Bool) : ℕ :=
  symbolsOpened (listedOneTimeProgram (S.verifierDescription.contents 0).schedules (S.proverDescription.contents 0) g false).moves.1 1 +
    S.bound.links * symbolsOpened (listedOneTimeProgram (S.verifierDescription.contents 0).schedules (S.proverDescription.contents 0) g true).moves.1 1

theorem opens_eq (g) : opens S g = let side := (S.verifierDescription.contents 0).schedules.pair.side g
    KL.asked (side.offline false).moves KL.given + S.bound.links * KL.asked (side.link false).moves KL.given := by
  simp only [opens, Counts.opened_eq]
  cases g <;> rfl

theorem points_eq (g) : (srcSite S staff).points g = opens S g := (opens_eq S g).symm

/-- The clause of `Sites.Secrets.Quiet` for one site. -/
def QuietAt (w : S.verifierDescription.iop.Weights) : Prop := ∀ set, S.proverDescription.isPartial set →
  ∀ Z a b c d, (S.verifierDescription.contents 0).layout.lineup = .far Z a b c d → ∀ layer < Z.layers,
    ∀ name ∈ ["heard", "q", "k"], tensorsOf ((S.verifierDescription.contents 0).layout.laid.headD []) (arrayOf w.1) layer name = 0

theorem quiet_each {J : CoServices} (secrets : J.Secrets) : secrets.Quiet ↔ ∀ i, QuietAt (J.member i) (secrets.own i).1 := Iff.rfl

theorem hushed_iff (U : KL.Ends.Lineup) (W) : U.hushed W ↔ ∃ Z a b c d, U = .far Z a b c d ∧ KL.Far.Hushed Z.layers W := by
  cases U <;> simp [KL.Ends.Lineup.hushed, KL.Ends.Lineup.core]

theorem hushed_set (files : ParsedVerifierDescription) (set) (w : files.rooms.Weights) :
    (files.rooms.files set).layout.lineup.hushed ((files.rooms.files set).layout.at .weight w.1 w.1) ↔
      (files.contents 0).layout.lineup.hushed (tensorsOf ((files.contents 0).layout.laid.headD []) w.1) := by
  have e : (files.rooms.files set).layout.at .weight w.1 w.1 = _ := files.full_outputsAgree.tensors set (w.at set)
  unfold KL.Ends.Lineup.hushed
  rw [e, KL.Final.Rooms.Proof.near files.rooms set 0]; rfl

variable {S staff}

theorem spares_iff (plans : staff.plans = S.proverDescription.contents) (g) : (srcSite S staff).Spares g ↔
    ∀ a ∈ (listedOneTimeProgram (S.verifierDescription.contents 0).schedules (S.proverDescription.contents 0) g false).data.1.view.answers, a.2.1 = 1 → a.1 = 2 := by
  rw [← plans]; cases g <;> rfl

theorem renews (plans : staff.plans = S.proverDescription.contents) : (srcSite S staff).member.Renews := by
  obtain ⟨-, ⟨a, b⟩, c⟩ := (Counts.renews_eq ..).1 S.renews
  show staff.Renews _
  rw [KL.Final.Rooms.Staff.Renews, KL.Final.Rooms.Staff.serves, plans]; exact ⟨b, a, c⟩

theorem quiet (first : staff.first = S.proverDescription.isPartial) (secrets : S.verifierDescription.iop.Secrets) :
    (srcSite S staff).member.Quiet (src secrets) ↔ QuietAt S secrets.1 := by
  unfold QuietAt; rw [← first]
  refine forall_congr' fun set => imp_congr_right fun part => (hushed_set S.verifierDescription set (src secrets).1).trans ((hushed_iff ..).trans ⟨?_, fun k => ?_⟩)
  · rintro ⟨Z, a, b, c, d, e, k⟩ _ _ _ _ _ e'
    cases e.symm.trans e'; exact k
  · obtain ⟨w, q⟩ := KL.Final.Rooms.Proof.quiet staff
    obtain ⟨Z, a, b, c, d, e, -⟩ := (hushed_iff ..).1 ((hushed_set S.verifierDescription set w).1 (q set part))
    exact ⟨Z, a, b, c, d, e, k Z a b c d e⟩

end Proofs.Sites
