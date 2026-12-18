-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commitment's parameters, a switch, and the model blocks. -/
import Sets.Hidden128K.Terms
import Sets.Hidden128K.Site
import Sets.Hidden128K.Facts
import Sets.Hidden128K.Walk
import Sets.Hidden128K.Read
import Direct.KinRooms
import Proofs.Family.Switched
open KL KL.Dsl
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Sets.Hidden128K
open _root_.Hidden128 (P D filed)
def mark : List UInt8 := "3146f136c90538af0d945df225d053b659d3895176ce6ac328fe8abcf5e76ebc".toUTF8.toList
theorem marked : Says.digest (tag ++ commitmentText parameters).toUTF8.toList = mark := by rw [Readable.digest_eq]; decide +kernel
theorem switches (more) : Proofs.Multiples.Switches P D (filed.map (·.1) ++ more) "mask/ints/family" :=
  ⟨by kern, by rw [_root_.Hidden128.chosen]; kern, by kern⟩
theorem several : 2 ≤ read.families.length ∧ Statements.testModelBlocks read ∧ ∀ m ∈ read.families, ∀ v ∈ m.value.parts, v.field "residual_gain" ∈ [.secret, .word "none"] :=
  ⟨by kern, Proofs.Multiples.blocked (by quick) (_root_.Hidden128.walk ⟨by kern, by kern⟩ _root_.Hidden128.lines_eq).1 _root_.Hidden128.spec_eq, by quick⟩
end Sets.Hidden128K
