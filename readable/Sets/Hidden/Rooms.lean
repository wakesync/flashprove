-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.Hidden.Entries
import Sets.Hidden.Inputs
namespace Sets.Hidden
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 37, root := some ⟨4294967296, 44⟩, laid }
def rooms : List (String × Readable.Room) := [("proof", room 0)]
end Sets.Hidden
