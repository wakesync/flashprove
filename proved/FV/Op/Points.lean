-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The code's points at drawn places: the meaning of points.rs. -/
import FV.Val
namespace FV.Op.Points

noncomputable def val (R : Base) (places : Val) (count n : ℕ) : Val := .table R count fun s => R.point (places.nat s % n)
noncomputable def eval (x : List Val) (w : List ℕ) : Val := val (if w.getD 0 0 = 0 then .F else .E) (x.getD 0 .none) (w.getD 1 0) (w.getD 2 0)
end FV.Op.Points
