-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Top.Room
import Sets.FastestClassifier.Inputs
namespace Sets.FastestClassifier
def room (i : Fin count) : Readable.Room := { inputs := inputs i, text := text i, safeguard := 31, root := some ⟨4294967296, 40⟩ }
def rooms : List (String × Readable.Room) := [("proof", room 0)]
end Sets.FastestClassifier
