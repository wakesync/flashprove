-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.Bf164KClassifier.Inputs
namespace Sets.Bf164KClassifier
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 34, root := some ⟨4294967296, 41⟩ }
def rooms : List (String × Readable.Room) := [("to1K", room 0), ("to2K", room 1), ("to4K", room 2)]
end Sets.Bf164KClassifier
