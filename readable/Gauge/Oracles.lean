-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The gauge of sum-checks, oracles and the index. -/
import Gauge.More
import Gauge.Ends
import Protocol.Circuit
import Protocol.Sets
import Protocol.Link
set_option linter.unusedSectionVars false
namespace Readable.Gauge
twin_pageG Protocol.Masks
instance : Plain Dim := {}
twin_structureG Summand Reduced Outcome
twinG laneWeights
@[denG] theorem den_onLanes [Setting] {ω r c} (h : den ω r c) : den ω (onLanes r) (laneWeights.V c) := fun ω le s e m => by
  rw [show onLanes r s.toWritten = laneWeights r s.toWritten from congrFun (if_pos (Option.isNone_iff_eq_none.2 m.plain.2.2.1)) _]
  exact (den_app laneWeights.den h :) ω le s e m
twin_pageG Protocol.Sumcheck
twin_pageG Protocol.Table
twin_pageG Protocol.Oracle
twin_pageG Protocol.Hiding.Tiling
twin_pageG Protocol.OpenOracles
twin_pageG Protocol.Sheet
twin_pageG Protocol.Sets
twin_pageG Protocol.Matrix
twin_pageG Protocol.ForProofs.Layouts
twin_pageG Protocol.Hiding.OverTiles
twin_pageG Protocol.Stack
twin_pageG Protocol.Planes
@[denG] theorem den_defineIndex [Setting] {ω n length width all} : den ω (defineIndex n length width all) (layIndex.V length width all >>= V.sealIndex n) :=
  den_index (by twinG)
@[denG] theorem den_tieFinish [Setting] {ω x y} (h : den ω x y) : den ω (Tie.finish x) (V.upTo 1 (max y.points.toLeaf.grade y.answers.grade) >>= fun _ => V.finish) :=
  den_finishTied (TiedLeaf.toLeaf.den (Tie.points.den h)) (Tie.answers.den h)
twin_structureG Text
twin_pageG Protocol.Opening
twin_pageG Protocol.Last
twin_pageG Protocol.Index
twin_pageG Protocol.Link
twin_pageG Protocol.Hiding.Rerun
twin_pageG Protocol.Circuit
end Readable.Gauge
