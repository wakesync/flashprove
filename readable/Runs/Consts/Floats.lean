-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Small
import Consts.Spins.All
/- The keys in bf16 meet the tests on their numbers. -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open KL KL.Klv KL.Bridge KL.Ends Consts Consts.Small
namespace Floats
theorem meets : ∀ x ∈ keys ++ Blend.keys, Meets x.1 x.2.1 x.2.2.1 x.2.2.2 256 := by kern
theorem suited : ∀ x ∈ keys ++ Blend.keys, Suits x.1 x.2.1 x.2.2.1 x.2.2.2 := by kern
theorem suits : ∀ x ∈ keys, x.1.suits (worked x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ (x.1.served ∨ x.1.spread) := by kern
theorem formed : ∀ x ∈ keys ++ Blend.keys, Small.formed x.1 := by
  obtain ⟨a, b, c⟩ := frames_formed
  simp only [keys, Blend.keys, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.forall_mem_cons, short, single, long, Blend.lineup, Small.formed, a, b, c, List.not_mem_nil, false_imp_iff, implies_true, and_self]
/-- For papers with the numbers of a key. -/
theorem stated {T : Papers} {L : Bridge.Setup} (k : (L.lineup, T.terms, T.slots, T.spans) ∈ keys ++ Blend.keys) (text) : Says.suits T L text := (suited _ k).suits (formed _ k) text
end Floats
