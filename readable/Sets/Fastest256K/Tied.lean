-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Texts
import Sets.Fastest.Walk
import Sets.Fastest256K.Keys
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Fastest256K
theorem walk : Fastest.read.walk = .ok (.ten _root_.Fastest.Z.bare) := _root_.Fastest.walk (by kern) (by kern)
theorem ties (i) (h : i < count) : Room (x i) (Z i) (lineup i) (text i) false := by
  obtain ⟨a, b⟩ := of_decide_eq_true (papers i h); have e : (x i).read = Fastest.read := Fastest.read_eq; have s := (_root_.Fastest256K.meets (k := _root_.Fastest256K.keys.getD i (0, 0, _root_.Fastest256K.plan16, 0)) (by interval_cases i <;> simp [_root_.Fastest256K.keys]) (Z i) [] (by interval_cases i <;> exact ⟨rfl, rfl, rfl⟩)).2.2 _ b
  refine ⟨fun _ => by rw [e, b]; exact Fastest.roping.2.2.2, ⟨_, _, _, Fastest.ofSpec parameters (key i), ofKeys i h⟩, by rw [e]; exact a, by rw [e]; exact ⟨by interval_cases i; all_goals exact walk, Fastest.offered, Fastest.keyed⟩, ?_⟩
  interval_cases i; all_goals exact s
end Sets.Fastest256K
