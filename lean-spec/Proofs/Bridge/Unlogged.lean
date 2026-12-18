-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Verifiers
/-! The earlier verifiers had an option for logging, which changes no value. -/
open KL.Klv
namespace Statements.Bridge.Quiet
theorem rounds_eq (log) : @KL.Act.rounds = fun α _ => @KL.Act.rounds α log := by
  funext α l mk works tree out acts
  induction acts <;> funext h i j <;> simp only [KL.Act.rounds, KL.Act.say_eq, KL.Act.Held.check, *]
theorem here_eq (log) : KL.Act.Held.checkHere log = KL.Act.Held.checkHere false := by funext h bs; simp only [KL.Act.Held.checkHere, KL.Act.say_eq]
theorem tied_eq (T log) : tied T log = tied T false := by funext I h l A o; unfold tied; rw [rounds_eq false]
theorem once_eq (T log) : once T log = once T false := by unfold once; rw [tied_eq]
theorem tests_eq (T log) : tests T log = tests T false := by unfold tests trials firstPass passes; rw [here_eq]
theorem online_eq (T s log) : online T s log = online T s false := by unfold online; rw [tests_eq, rounds_eq false]
theorem heads_eq (log) : Kept.heads log = Kept.heads false := by unfold Kept.heads; simp only [once_eq _ log, tied_eq _ log]
end Statements.Bridge.Quiet
open Statements Bridge.Quiet in
theorem Bridge.unlogged : Statements.Bridge.Unlogged := fun files n log => by
  constructor
  · unfold explicitSlotVerifier Readable.verifierOf Proofs.Closed.runKeyed Proofs.Closed.run KL.Entry.verifyClosed verifyKept
    simp only [Bridge.Quiet.heads_eq log, Bridge.Quiet.online_eq _ _ log]
  · unfold sameWeightsVerifier Readable.twinVerifierOf Proofs.ClosedTwin.runTwinKeyed KL.Bond.verifyClosed Kept.run
    simp only [Bridge.Quiet.heads_eq log, Bridge.Quiet.online_eq _ _ log]
