-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceTies.lean: under keys for batch and one-time files, the service is the compiler's behind the indexers with public additions, and verifier and commitments of 6 are those of 1. -/
import KL.FinalOnceWhole
import KL.FinalOnceRooms
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped Classical
/-- **The service under keys** first makes the indexes of the one-time programs. Then it is the honest side that the compiler lays out for the protocol with their tags in its first bytes, and adds what it computes from public things. -/
theorem Once.service_isCompiled {setup : Setup} (provider : Provider setup) {safeguard weights} (routine : Routine setup provider.plans safeguard weights) :
    let bytes made := setup.stamped setup.own made; let n := setup.schedules.describe.length; let S made := setup.kernel.under (setup.names (bytes made)) n; let first := (provider.somePlaces, someTag)
    let tables made := (routine.tables.named (setup.names (bytes made))).tagged n
    let honest made trees := (((S made).customs provider.planned (tables made) (S made).bareKinds id id first).honest.laidOut ((S made).laidAll provider.planned (S made).bareKinds id) ((S made).even provider.planned (tables made) (S made).bareKinds id id first) trees (2 ^ 35))
    (∀ made trees, provider.taggedUnder (bytes made) routine.tables trees = honest made trees) ∧ (setup.stamping.run = setup.outer.make.asExperimentStep ∧ setup.stamping.bytes = bytes ∧ setup.stamping.stamp = setup.outer.stamp) ∧
    provider.onceService routine = (((Service.after setup.stamping.run fun made => (provider.taggedUnder (bytes made) routine.tables setup.kernel.forest).service (weights, safeguard)).recast (Setup.addingBehind setup.stamping fun _ => id)).onRequests
      fun _ member => withClass ((provider.score weights member).getD 0) member).underRule endRule ∧
    ∀ budget, provider.onceServiceWithLinks routine budget = (((Service.after setup.stamping.run fun made => ((provider.taggedUnder (bytes made) routine.tables provider.trees).linkingService (provider.renewingUnder (bytes made) routine.tables provider.trees) (weights, safeguard)).within budget).recast
      (Setup.addingBehindLinked setup.stamping fun _ => id)).grading (setup.kernel.scores provider.firstClass weights)).underRule endRule :=
  ⟨fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, rfl, fun _ => rfl⟩
end KL.Final
