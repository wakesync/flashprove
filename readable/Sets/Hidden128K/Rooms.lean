-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.Hidden128K.Entries
import Sets.Hidden128K.Inputs
namespace Sets.Hidden128K
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 39, root := some ⟨4294967296, 46⟩, laid }
def rooms : List (String × Readable.Room) := [("to16K", room 0), ("to32K", room 1), ("to64K", room 2), ("to128K", room 3)]
end Sets.Hidden128K
