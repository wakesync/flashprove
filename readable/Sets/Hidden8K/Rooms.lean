-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.Hidden8K.Entries
import Sets.Hidden8K.Inputs
namespace Sets.Hidden8K
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 38, root := some ⟨4294967296, 45⟩, laid }
def rooms : List (String × Readable.Room) := [("to1K", room 0), ("to4K", room 1), ("to8K", room 2)]
end Sets.Hidden8K
