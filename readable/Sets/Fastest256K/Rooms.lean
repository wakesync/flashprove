-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.Fastest256K.Inputs
namespace Sets.Fastest256K
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 30, root := some ⟨4294967296, 40⟩ }
def rooms : List (String × Readable.Room) := [("to16K", room 0), ("to32K", room 1), ("to64K", room 2), ("to128K", room 3), ("to256K", room 4)]
end Sets.Fastest256K
