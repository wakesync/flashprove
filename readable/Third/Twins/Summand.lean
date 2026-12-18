-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the page Sumcheck, but for the run. -/
import Third.Transcript
import Direct.Twins.Summand
noncomputable section
namespace Readable.Direct.Thd
twin_structureT Summand Reduced Outcome
abbrev _root_.Readable.Direct.Thd.Summand.V.veilsAll [Setting] (_ : Summand.V) := false
twinT Dim.point Summand.dense Reduced.coef Reduced.eq Summand.masked Summand.bound Summand.has Summand.operands Summand.degreeAt
twinT Summand.lastDegree Summand.rounds Summand.placed Degrees.ranking Degrees.weights degrees padsOf
def laneWeights.V [Setting] (r : List CoinV) : Thd.V LeafV := Thd.V.define ⟨[32], onFirst fun v => onNone (eqAtV (r.take 5) v)⟩
@[denT] theorem den_onLanes [Setting] {ω r c} : den ω r c → den ω (onLanes r) (laneWeights.V c) := fun h =>
  den_congr (m' := monadLift (define "eq" (arr v < 32; eqAt (r.take 5) v))) (den_define (by twinT)) fun _ s _ ⟨_, i⟩ => by
    simp only [onLanes, monadLift, MonadLift.monadLift, W.run_bind, W.run_get, i.late.2, Option.isNone_some, Bool.false_eq_true, if_false]
twinT Summand.alongNodes Summand.degree Summand.fits Summand.reduce
end Readable.Direct.Thd
