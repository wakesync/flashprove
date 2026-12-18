-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.HiddenBf16.Inputs
namespace Sets.HiddenBf16
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 36, root := some ⟨4294967296, 43⟩ }
def rooms : List (String × Readable.Room) := [("proof", room 0)]
end Sets.HiddenBf16
