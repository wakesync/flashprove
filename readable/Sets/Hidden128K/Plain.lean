-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Doors
import Sets.Hidden128K.Plain0
import Sets.Hidden128K.Plain1
import Sets.Hidden128K.Plain2
import Sets.Hidden128K.Plain3
open KL.Menu Consts
namespace Hidden128
theorem sketched : Sketched P D bodyOnce ungated sketches := ⟨each_of 4 (by kern) fun
  | 0, _ => ⟨_, .head _, good0⟩
  | 1, _ => ⟨_, .tail _ (.head _), good1⟩
  | 2, _ => ⟨_, .tail _ (.tail _ (.head _)), good2⟩
  | 3, _ => ⟨_, .tail _ (.tail _ (.tail _ (.head _))), good3⟩
  | _ + 4, h => absurd h (by omega), List.ne_nil_of_length_pos (by kern), by kern⟩
end Hidden128
