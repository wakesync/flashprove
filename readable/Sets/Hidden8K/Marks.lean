-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commitment's parameters, a switch, and the model blocks. -/
import Sets.Hidden8K.Terms
import Sets.Hidden8K.Site
import Sets.Hidden8K.Facts
import Sets.Hidden8K.Walk
import Sets.Hidden8K.Read
import Direct.KinRooms
import Proofs.Family.Switched
open KL KL.Dsl
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Sets.Hidden8K
open _root_.Hidden8 (P D filed)
def mark : List UInt8 := "2dcdc88b6d7307a6f4c6ab9631e075fb38831b0574d58d195671e1507b8a389f".toUTF8.toList
theorem marked : Says.digest (tag ++ commitmentText parameters).toUTF8.toList = mark := by rw [Readable.digest_eq]; decide +kernel
theorem switches (more) : Proofs.Multiples.Switches P D (filed.map (·.1) ++ more) "mask/ints/family" :=
  ⟨by kern, by rw [_root_.Hidden8.chosen]; kern, by kern⟩
theorem several : 2 ≤ read.families.length ∧ Statements.testModelBlocks read ∧ ∀ m ∈ read.families, ∀ v ∈ m.value.parts, v.field "residual_gain" ∈ [.secret, .word "none"] :=
  ⟨by kern, Proofs.Multiples.blocked (by quick) (_root_.Hidden8.walk ⟨by kern, by kern⟩ _root_.Hidden8.lines_eq).1 _root_.Hidden8.spec_eq, by quick⟩
end Sets.Hidden8K
