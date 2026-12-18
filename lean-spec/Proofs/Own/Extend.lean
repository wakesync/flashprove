-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Judges.Witnesses
import Proofs.Long.PartialExist
import Proofs.Own.Patch
import Proofs.Witnesses.Theorems

open scoped Proofs.Conditions

/-! Prover setups and partial prover descriptions, completed to all secrets. -/

noncomputable section
open scoped Classical
namespace Proofs.Own
open Statements
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} {s : files.iop.Secrets}

theorem others [files.Faithful] (plans : ProverSetup files {s}) : ∃ T : Tables files, T.AllWitnesses plans.description := by
  obtain ⟨all, e⟩ := (Witnesses.witnessesExist_of files.outputsAgree files.verdictsAgree plans.accepted).2.2 ⟨s.1⟩
  exact ⟨all.tables, e ▸ all.allWitnesses⟩

def total [files.Faithful] (plans : ProverSetup files {s}) : ProverSetup files := { plans with
  tables := patched plans.description (· = s) plans.tables (others plans).choose
  areWitnesses x _ := patched_all (B := fun _ p texts => files.iop.Admitted p (withoutScores texts)) plans.areWitnesses (fun x _ => (others plans).choose_spec x) x }

variable (plans : ProverSetup files {s})

theorem total_same [files.Faithful] (classes) : Same { plans.provers with scoresToTry := classes } (total plans).provers.both (total plans).provers.onlineProver s :=
  patched_same (Good := (· = s)) _ rfl (plans.areWitnesses s rfl) plans.alone classes

theorem total_service [files.Faithful] (classes) : HonestProvers.service { plans.provers with scoresToTry := classes } s = HonestProvers.service { (total plans).provers with scoresToTry := classes } s :=
  (total_same plans classes).service.symm

theorem total_renews [files.Faithful] (classes b) : HonestProvers.renewingService { plans.provers with scoresToTry := classes } b s = HonestProvers.renewingService { (total plans).provers with scoresToTry := classes } b s :=
  ((total_same plans classes).renews b).symm

theorem service_eq [files.Faithful] : plans.provers.service s = (total plans).provers.service s := total_service plans plans.scoresToTry
theorem renews_eq [files.Faithful] (b) : plans.provers.renewingService b s = (total plans).provers.renewingService b s := total_renews plans plans.scoresToTry b

theorem total_framed [files.Faithful] (classes x) : let H := HonestProvers.labelled { plans.provers with scoresToTry := classes } x; let H' := HonestProvers.labelled { (total plans).provers with scoresToTry := classes } x
    H.service s = H'.service s ∧ ∀ b, H.renewingService b s = H'.renewingService b s :=
  have k := patched_framed (Good := (· = s)) (others plans).choose rfl (plans.areWitnesses s rfl) plans.alone classes x
  ⟨k.service.symm, fun b => (k.renews b).symm⟩

def totalChoices [files.Faithful] (c : WitnessChoices files {s}) : WitnessChoices files .univ := ⟨c.last, fun i => total (c.proverSetup i), c.same⟩

section
variable {files : ParsedVerifierDescription} {s : files.iop.Secrets} (plans : PartialProverDescription files) {ι : Type} (T : ι → Tables files)

theorem partial_others [files.Faithful] : ∃ T : Tables files, T.AllWitnesses plans.contents fun x p l => plans.Fits x p l ∧ plans.isPartial p.1 = false := by
  obtain empty | some := isEmpty_or_nonempty files.iop.Weights
  · exact ⟨⟨0, 0, 0⟩, fun x => empty.elim x.1⟩
  obtain ⟨-, other, -, e, -, T, ok⟩ := Proved.longBf16WitnessesExist files plans.contents plans.isPartial plans.accepted (.inl some)
  exact ⟨T, fun x string => (ok x string).imp_right fun k p l a => k p l (other.total x p l (e ▸ a.2) (plans.admitted x p l a.1))⟩

def Right (x : files.iop.Secrets) : Prop := ∀ c, (T c).AreWitnesses plans.contents x (plans.Fits x)

/-- Where the tables aren't witnesses, nothing fits a partial component. -/
abbrev narrowed : PartialProverDescription files := { plans with
  Fits x p l := plans.Fits x p l ∧ (Right plans T x ∨ plans.isPartial p.1 = false)
  admitted x p l a := plans.admitted x p l a.1
  total x p l a b := ⟨plans.total x p l a b, .inr a⟩ }

abbrev filled [files.Faithful] (c : ι) : Tables files := patched plans.contents (Right plans T) (T c) (partial_others plans).choose

theorem filled_all [files.Faithful] (c) : (filled plans T c).AllWitnesses plans.contents (narrowed plans T).Fits :=
  patched_all (fun x k string => (k c string).imp_right fun k p l a => k p l a.1)
    fun x wrong string => ((partial_others plans).choose_spec x string).imp_right fun k p l a => k p l (a.imp_right (·.resolve_left wrong))

variable {plans T} in
theorem narrowed_fits (right : Right plans T s) : plans.Fits s = (narrowed plans T).Fits s := by
  funext p l; exact propext (and_iff_left (.inl right)).symm
end

def totalJudge {J : Judge} (plans : JudgeProverSetup J) : JudgeProverSetup J := patchedJudge plans (Proved.judgeWitnessesExist J plans).2.1.choose

theorem totalJudge_all {J : Judge} (plans : JudgeProverSetup J) : (totalJudge plans).AllWitnesses :=
  have k := (Proved.judgeWitnessesExist J plans).2.1.choose_spec
  patchedJudge_all plans k.1 k.2

end Proofs.Own
