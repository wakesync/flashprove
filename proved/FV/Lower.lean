-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From the file that "klv seal" writes for a plan to the Rust verifier's programs. -/
import FV.Lower.Batch
import FV.Lower.Once
import KL.KeptText
import KL.OnceKlv
namespace FV

structure Programs where
  (weights safeguard batch : ByteArray)

/-- There is a slot, and only shared slots have the empty layout. -/
def seated (T : KL.Klv.Papers) : Bool := 0 < T.slots ∧ (T.spans = 0 → T.lists.isEmpty = false)

def lower (sealed : ByteArray) : Except String Programs := do
  let some k := (KL.Klv.readKept sealed).filter fun k => !k.papers.open && !k.papers.openOnce && seated k.papers | throw "not a sealed file"
  pure ⟨← Low.onceProgram k false, ← Low.onceProgram k true, ← Low.batchProgram k⟩
end FV
