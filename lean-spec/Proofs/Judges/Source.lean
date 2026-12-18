-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceJudgeServe
import Proofs.Prover.Source
import Proofs.Serves.Written

/-! The implementation's completeness of a judge's batches with tags, for any witnesses that meet the plans, with the page's table of salts. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Judges.Source
open KL KL.Klv KL.Final KL.Spun FlashProve FlashProve.Compiler VerifiableInference Proofs.Serves
variable (judge : Final.Judge) (X : Scrolls) (W : judge.kernel.Witnesses) (y : Names judge.kernel.Mode)

/-- The kernel and its tables under these bytes, with tags. -/
abbrev under := judge.kernel.under y judge.schedules.describe.length
abbrev tables {judge : Final.Judge} (W : judge.kernel.Witnesses) (y) : (under judge y).Witnesses := (W.named y).tagged _

abbrev side := (under judge y).dressed (X.plans judge.schedules.pair) (tables W y) ((), someTag) (2 ^ 26)
abbrev renewals := (under judge y).later (X.plans judge.schedules.pair) (tables W y) (X.links judge.schedules.pair) ((), someTag) (2 ^ 26)

theorem kernel_ok : judge.kernel.passes ∧ judge.kernel.Settled ∧ judge.kernel.Rights :=
  have c := (Says.Judging.checked judge.accepted).1
  ⟨c.passes, fun s => ⟨c.settled s, ⟨(Spun.settled c s).2.1⟩⟩, fun s => (c.forces s).2.2, c.blind⟩

variable {judge X W} (ok : judge.Planned X) (meets : judge.kernel.Meets (X.plans judge.schedules.pair) W)
include ok

theorem plans_honest : Klv.honest judge.schedules X judge.certificates (tier judge.schedules.pair) := (Bool.and_eq_true_iff.1 ok).1

omit ok in
theorem tagged_ok (formed : judge.Formed) : judge.taggedKernel.passes ∧ judge.taggedKernel.Settled ∧ judge.taggedKernel.Rights :=
  have c := Spun.vouched_tagged (front := judge.schedules.describe.length) (Says.Judging.checked judge.accepted).1 formed.free formed.none
  ⟨c.passes, fun s => ⟨c.settled s, ⟨(Spun.settled c s).2.1⟩⟩, fun s => (c.forces s).2.2, c.blind⟩

variable (formed : judge.Formed)
include meets formed

theorem meets_tagged : judge.taggedKernel.Meets (X.plans judge.schedules.pair) (W.tagged _) :=
  meets.pointed formed.free (honest_unkeyed (plans_honest ok))

omit ok meets in
theorem under_ok : (under judge y).passes ∧ (under judge y).Settled ∧ (under judge y).Rights :=
  have F := Spun.formedNamed y formed
  have c := Spun.vouched_tagged (front := judge.schedules.describe.length) ((Says.Judging.checked judge.accepted).1.renamed y.bound y.guardBound y.frame y.guardFrame y.describe) F.free F.none
  ⟨c.passes, fun s => ⟨c.settled s, ⟨(Spun.settled c s).2.1⟩⟩, fun s => (c.forces s).2.2, c.blind⟩

theorem planned_under : (under judge y).Planned (X.plans judge.schedules.pair) (tables W y) X.certs X.tails := by
  have h := plans_honest ok
  obtain ⟨⟨a, b, d, e⟩, -⟩ := honest_plain (S := judge.kernel) h rfl rfl rfl
  have all : judge.kernel.Planned (X.plans judge.schedules.pair) W X.certs X.tails := ⟨a, b, ⟨(of_decide_eq_true (Bool.and_eq_true_iff.1 h).2).1.1, d⟩, meets, e⟩
  exact (all.named y).tagged (Spun.formedNamed y formed).free (honest_unkeyed h)

theorem writesFirst (x) : WritesFirst (side judge X W y) (renewals judge X W y) x (fun mode => (under judge y).IsRight mode x.1.1 x.2.1) (fun m => W.admits m.1) := by
  have a := planned_under y ok meets formed
  obtain ⟨yes, one, right⟩ := under_ok y formed
  intro hash finds r mr _ setup e mode tape mt requests admitted
  obtain ⟨rfl, rfl⟩ := spun_setup (S := under judge y) _ _ e mode
  rw [(release_commitments (h := hash) (c := (side judge X W y).committers mode x r)).1]
  exact Spun.written_first (S := under judge y) (L := X.links judge.schedules.pair) _ _ yes a.plans one a.meets right a.sizes.2
    hash finds x mode r tape ⟨Serves.full mr, Serves.full mt⟩ requests admitted _ _
    (prove_files (h := hash) _ ((side judge X W y).committers mode x r) _ _ 0).2.2

theorem writesAfter (more : honestLinks judge.schedules X) (x) :
    WritesAfter (side judge X W y) (renewals judge X W y) x (fun mode => (under judge y).IsRight mode x.1.1 x.2.1) (fun m => W.admits m.1) := by
  have a := planned_under y ok meets formed
  obtain ⟨⟨-, links, -, light', -⟩, -⟩ := links_plain (S := judge.kernel) (plans_honest ok) more rfl rfl rfl (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0
  obtain ⟨yes, one, right⟩ := under_ok y formed
  intro hash finds r mr _ setup e j fresh mf mode tape mt requests admitted
  obtain ⟨rfl, rfl⟩ := spun_setup (S := under judge y) _ _ e mode
  rw [(release_commitments (h := hash) (c := (side judge X W y).committers mode x r)).1]
  exact Spun.written_after (S := under judge y) _ _ yes a.plans (PairLinks.passes_named _ _ links) one a.meets right a.sizes.2 (fun s => Pair.toils_named _ _ (light' s))
    hash finds x mode j r fresh tape ⟨Serves.full mr, Serves.full mf, Serves.full mt⟩ requests admitted _ _ rfl rfl rfl

end Proofs.Judges.Source
