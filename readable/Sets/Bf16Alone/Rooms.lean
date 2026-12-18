-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.Bf16Alone.Inputs
namespace Sets.Bf16Alone
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 35, root := some ⟨4294967296, 42⟩ }
def rooms : List (String × Readable.Room) := [("proof", room 0)]
end Sets.Bf16Alone
