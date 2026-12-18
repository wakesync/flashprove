-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Schedule. -/
import Direct.Twins.Layer
import Direct.Twins.Head
import Protocol.ForProofs.Order
noncomputable section
namespace Readable.Direct
open Model
@[den] theorem den_orElse [Setting] {α β} [Sem α β] {ω} {a : Option α} {b f g} (h : den ω a b) (k : den ω f g) :
    den ω (a.orElse f) (b.orElse g) := by cases h; exacts [.some ‹_›, k _ le_rfl () () rfl]
@[den] theorem den_underPrime [Setting] {ω n} : den ω (underPrime n) (V.require (decide (n ≤ 120))) := den_require
instance : Plain Reader := {}
twin_structure Planned Timetable
twin reader Planned.numbers Timetable.stage schedule
end Readable.Direct
