-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest8KPacked.Texts
import Sets.Fastest.Walk
import Sets.Fastest.Keys
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Fastest8KPacked
theorem walk : Fastest.read.walk = .ok (.ten _root_.Fastest.Z.bare) := _root_.Fastest.walk (by kern) (by kern)
theorem ties (i) (h : i < count) : Room (x i) (Z i) (lineup i) (text i) false := by
  obtain ⟨a, b⟩ := of_decide_eq_true (papers i h); have e : (x i).read = Fastest.read := Fastest.read_eq; have s := (_root_.Fastest.shared ((terms i).rows, slots i / spans i) (by clear * - h; revert i; decide)).1.1
  refine ⟨fun _ => by rw [e, b]; exact Fastest.roping.2.2.2, ⟨_, _, _, Fastest.ofSpec parameters (key i), ofKeys i h⟩, by rw [e]; exact a, by rw [e]; exact ⟨by interval_cases i; all_goals exact walk, Fastest.offered, Fastest.keyed⟩, ?_⟩
  interval_cases i; all_goals exact _root_.Fastest.fine.suits _ [] b s
end Sets.Fastest8KPacked
