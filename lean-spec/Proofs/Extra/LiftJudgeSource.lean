-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Judges.Source

/-! The implementation's completeness of a judge's batches with tags, under any bytes, for any witnesses that meet the plans, with the page's table of salts. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Judges.Framed.Source
open KL KL.Klv KL.Final KL.Spun FlashProve FlashProve.Compiler VerifiableInference Proofs.Serves
open Proofs.Judges.Source (kernel_ok plans_honest)
variable (judge : Final.Judge) (X : Scrolls) (W : judge.kernel.Witnesses) (y : Names judge.kernel.Mode) (n : ℕ)


abbrev tagged : Spun HashCore.F128.p128 := judge.kernel.tagged n
/-- The kernel and its tables under these bytes, with tags. -/
abbrev under := judge.kernel.under y n
abbrev tables {judge : Final.Judge} (W : judge.kernel.Witnesses) (y n) : (under judge y n).Witnesses := (W.named y).tagged _

abbrev side := (under judge y n).dressed (X.plans judge.schedules.pair) (tables W y n) ((), someTag) (2 ^ 26)
abbrev renewals := (under judge y n).later (X.plans judge.schedules.pair) (tables W y n) (X.links judge.schedules.pair) ((), someTag) (2 ^ 26)


variable {judge X W} (ok : judge.Planned X) (meets : judge.kernel.Meets (X.plans judge.schedules.pair) W)
include ok


omit ok in
theorem tagged_ok (formed : judge.Formed) : (tagged judge n).passes ∧ (tagged judge n).Settled ∧ (tagged judge n).Rights :=
  have c := Spun.vouched_tagged (front := n) (Says.Judging.checked judge.accepted).1 formed.free formed.none
  ⟨c.passes, fun s => ⟨c.settled s, ⟨(Spun.settled c s).2.1⟩⟩, fun s => (c.forces s).2.2, c.blind⟩

variable (formed : judge.Formed)
include meets formed

theorem meets_tagged : (tagged judge n).Meets (X.plans judge.schedules.pair) (W.tagged _) :=
  meets.pointed formed.free (honest_unkeyed (plans_honest ok))

omit ok meets in
theorem under_ok : (under judge y n).passes ∧ (under judge y n).Settled ∧ (under judge y n).Rights :=
  have F := Spun.formedNamed y formed
  have c := Spun.vouched_tagged (front := n) ((Says.Judging.checked judge.accepted).1.renamed y.bound y.guardBound y.frame y.guardFrame y.describe) F.free F.none
  ⟨c.passes, fun s => ⟨c.settled s, ⟨(Spun.settled c s).2.1⟩⟩, fun s => (c.forces s).2.2, c.blind⟩

theorem planned_under : (under judge y n).Planned (X.plans judge.schedules.pair) (tables W y n) X.certs X.tails := by
  have h := plans_honest ok
  obtain ⟨⟨a, b, d, e⟩, -⟩ := honest_plain (S := judge.kernel) h rfl rfl rfl
  have all : judge.kernel.Planned (X.plans judge.schedules.pair) W X.certs X.tails := ⟨a, b, ⟨(of_decide_eq_true (Bool.and_eq_true_iff.1 h).2).1.1, d⟩, meets, e⟩
  exact (all.named y).tagged (Spun.formedNamed y formed).free (honest_unkeyed h)

theorem writesFirst (x) : WritesFirst (side judge X W y n) (renewals judge X W y n) x (fun mode => (under judge y n).IsRight mode x.1.1 x.2.1) (fun m => W.admits m.1) := by
  have a := planned_under y n ok meets formed
  obtain ⟨yes, one, right⟩ := under_ok y n formed
  intro hash finds r mr _ setup e mode tape mt requests admitted
  obtain ⟨rfl, rfl⟩ := spun_setup (S := under judge y n) _ _ e mode
  rw [(release_commitments (h := hash) (c := (side judge X W y n).committers mode x r)).1]
  exact Spun.written_first (S := under judge y n) (L := X.links judge.schedules.pair) _ _ yes a.plans one a.meets right a.sizes.2
    hash finds x mode r tape ⟨Serves.full mr, Serves.full mt⟩ requests admitted _ _
    (prove_files (h := hash) _ ((side judge X W y n).committers mode x r) _ _ 0).2.2

theorem writesAfter (more : honestLinks judge.schedules X) (x) :
    WritesAfter (side judge X W y n) (renewals judge X W y n) x (fun mode => (under judge y n).IsRight mode x.1.1 x.2.1) (fun m => W.admits m.1) := by
  have a := planned_under y n ok meets formed
  obtain ⟨⟨-, links, -, light', -⟩, -⟩ := links_plain (S := judge.kernel) (plans_honest ok) more rfl rfl rfl (budget := ⟨0, 0⟩) (Nat.zero_le _) 0 0
  obtain ⟨yes, one, right⟩ := under_ok y n formed
  intro hash finds r mr _ setup e j fresh mf mode tape mt requests admitted
  obtain ⟨rfl, rfl⟩ := spun_setup (S := under judge y n) _ _ e mode
  rw [(release_commitments (h := hash) (c := (side judge X W y n).committers mode x r)).1]
  exact Spun.written_after (S := under judge y n) _ _ yes a.plans (PairLinks.passes_named _ _ links) one a.meets right a.sizes.2 (fun s => Pair.toils_named _ _ (light' s))
    hash finds x mode j r fresh tape ⟨Serves.full mr, Serves.full mf, Serves.full mt⟩ requests admitted _ _ rfl rfl rfl

end Proofs.Judges.Framed.Source
