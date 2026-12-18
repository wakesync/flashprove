-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.Bf1616K128K.Inputs
namespace Sets.Bf1616K128K
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 33, root := some ⟨4294967296, 41⟩ }
def rooms : List (String × Readable.Room) := [("bf16-16K-total", room 0), ("bf16-32K-total", room 1), ("bf16-64K-total", room 2), ("bf16-128K-total", room 3), ("bf16-16K", room 4), ("bf16-32K", room 5), ("bf16-64K", room 6), ("bf16-128K", room 7)]
end Sets.Bf1616K128K
