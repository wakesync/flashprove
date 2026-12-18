-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Direct.Twins.Oracle
import Direct.Twins.Words
import Protocol.OpenOracles
noncomputable section
namespace Readable.Direct
twin_structure SheetState
instance : Plain Readable.Sheet := {}
twin_structure Pool
instance : Plain Readable.Lasting := {}
instance : Plain Readable.Words := {}
twin_structure WordTerm
twin_structure Opening
twin_structure Bounded
instance : Plain Readable.Placement := {}
instance : Plain Readable.Area := {}
twin_structure TileClaim
@[den] theorem den_modifyHead [Setting] {ω α β} [Sem α β] {f : α → α} {g} {l : List α} {m} (h : den ω f g) (u : den ω l m) :
    den ω (l.modifyHead f) (List.modifyHead g m) := by cases u; exacts [.nil, .cons (den_app h ‹_› :) ‹_›]
twin_page Protocol.Hiding.Tiling
twin_structure Kept
twin_structure RowClaim
twin_structure Stack
twin_structure Tie
twin_structure Oracles
twin_page Protocol.OpenOracles
end Readable.Direct
