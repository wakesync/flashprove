-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commitment's parameters, a switch, and the model blocks. -/
import Sets.Hidden.Terms
import Sets.Hidden.Site
import Sets.Hidden.Facts
import Sets.Hidden.Walk
import Sets.Hidden.Read
import Direct.KinRooms
import Proofs.Family.Switched
open KL KL.Dsl
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Sets.Hidden
open _root_.Hidden (P D filed)
def mark : List UInt8 := "cc745eb6daca7ed3613fa8e79d071c419b430b25fac2da2ffa18dc7e95558ea6".toUTF8.toList
theorem marked : Says.digest (tag ++ commitmentText parameters).toUTF8.toList = mark := by rw [Readable.digest_eq]; decide +kernel
theorem switches (more) : Proofs.Multiples.Switches P D (filed.map (·.1) ++ more) "mask/ints/family" :=
  ⟨by kern, by rw [_root_.Hidden.chosen]; kern, by kern⟩
theorem several : 2 ≤ read.families.length ∧ Statements.testModelBlocks read ∧ ∀ m ∈ read.families, ∀ v ∈ m.value.parts, v.field "residual_gain" ∈ [.secret, .word "none"] :=
  ⟨by kern, Proofs.Multiples.blocked (by quick) (_root_.Hidden.walk ⟨by kern, by kern⟩ _root_.Hidden.lines_eq).1 _root_.Hidden.spec_eq, by quick⟩
end Sets.Hidden
