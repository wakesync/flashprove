-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the page Sumcheck, but for the run. -/
import Direct.Advice
import Protocol.Sumcheck
noncomputable section
namespace Readable.Direct
instance : Plain Dim := {}
instance : Plain Degrees := {}
twin_structure Summand Reduced Outcome
abbrev _root_.Readable.Summand.V.veilsAll (_ : Summand.V) := false
twin Dim.point Summand.dense Reduced.coef Reduced.eq Summand.masked Summand.bound Summand.has Summand.operands Summand.degreeAt
twin Summand.arrays Summand.veiled Reduced.unveiled
twin Summand.lastDegree Summand.rounds Summand.placed laneWeights Degrees.ranking Degrees.weights degrees padsOf
@[den] theorem den_onLanes [Setting] {ω r c} : den ω r c → den ω (onLanes r) (laneWeights.V c) := fun h =>
  den_congr (m' := monadLift (laneWeights r)) (den_app laneWeights.den h :) fun _ s _ m => by
    simp only [onLanes, monadLift, MonadLift.monadLift, W.run_bind, W.run_get, m.plain.2.2.2.1, Option.isNone_none, if_true]
twin Summand.alongNodes Summand.degree Summand.fits Summand.reduce
end Readable.Direct
