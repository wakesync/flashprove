-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Doors
import Sets.Hidden8K.Plain0
import Sets.Hidden8K.Plain1
import Sets.Hidden8K.Plain2
import Sets.Hidden8K.Plain3
import Sets.Hidden8K.Plain4
import Sets.Hidden8K.Plain5
open KL.Menu Consts
namespace Hidden8
theorem sketched : Sketched P D bodyOnce ungated sketches := ⟨each_of 6 (by kern) fun
  | 0, _ => ⟨_, .head _, good0⟩
  | 1, _ => ⟨_, .tail _ (.head _), good1⟩
  | 2, _ => ⟨_, .tail _ (.tail _ (.head _)), good2⟩
  | 3, _ => ⟨_, .tail _ (.tail _ (.tail _ (.head _))), good3⟩
  | 4, _ => ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), good4⟩
  | 5, _ => ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), good5⟩
  | _ + 6, h => absurd h (by omega), List.ne_nil_of_length_pos (by kern), by kern⟩
end Hidden8
