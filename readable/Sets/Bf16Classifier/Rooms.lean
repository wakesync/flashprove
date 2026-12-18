-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.Bf16Classifier.Inputs
namespace Sets.Bf16Classifier
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 34, root := some ⟨4294967296, 41⟩ }
def rooms : List (String × Readable.Room) := [("proof", room 0)]
end Sets.Bf16Classifier
