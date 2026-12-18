-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge of sum-checks, oracles and the index. -/
import Gauge.Advice.More
import Gauge.Advice.Ends
import Protocol.Circuit
import Protocol.Link
set_option linter.unusedSectionVars false
namespace Readable.Advised
twin_pageA Protocol.Masks
instance : Plain Dim := {}
twin_structureA Summand Reduced Outcome
twinA laneWeights
@[denA] theorem den_onLanes [Setting] {ω r c} (h : den ω r c) : den ω (onLanes r) fun z => (if z.late.isSome then V.define ⟨[32], onFirst fun _ => onNone 0⟩ else laneWeights.V c) z :=
  fun ω le s e m z b z' u k => by
    rw [show onLanes r s.toWritten = _ from apply_ite (fun x : W Leaf => x s.toWritten) .., ← Option.not_isSome]; erw [m.modulus.1, k.1]
    dsimp only at u; cases c : z.late.isSome <;> rw [c] at u
    exacts [(den_app laneWeights.den h :) ω le s e m z b z' u k, den_define (den_arr (den_onFirst fun _ l _ _ i => den_onNone (den_eqAt (den_take h) _ l _ _ i))) ω le s e m z b z' u k]
twin_pageA Protocol.Sumcheck
twin_pageA Protocol.Table
twin_pageA Protocol.Oracle
twin_pageA Protocol.Hiding.Tiling
twin_pageA Protocol.OpenOracles
twin_pageA Protocol.Sheet
twin_pageA Protocol.Matrix
twin_pageA Protocol.ForProofs.Layouts
twin_pageA Protocol.Hiding.OverTiles
twin_pageA Protocol.Stack
twin_pageA Protocol.Planes
@[denA] theorem den_defineIndex [Setting] {ω n length width all} : den ω (defineIndex n length width all) (layIndex.V length width all >>= V.sealIndex n) :=
  den_index (by twinA)
twin_structureA Text
twin_pageA Protocol.Opening
twin_pageA Protocol.Last
twin_pageA Protocol.Index
twin_pageA Protocol.Link
twin_pageA Protocol.Hiding.Rerun
twin_pageA Protocol.Circuit
end Readable.Advised
