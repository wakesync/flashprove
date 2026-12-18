-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.HiddenBf168K.Inputs
namespace Sets.HiddenBf168K
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 36, root := some ⟨4294967296, 43⟩ }
def rooms : List (String × Readable.Room) := [("to1K", room 0), ("to2K", room 1), ("to4K", room 2), ("to8K", room 3)]
end Sets.HiddenBf168K
