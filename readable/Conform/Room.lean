-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The comparison of a description with a closed key as emit compiles it, on the files that have its numbers. -/
import Conform.Matches
import Emit.Room
namespace Readable.Room
variable (r : Room) (given : String → Option ByteArray) (texts texts' : KL.Main.Sources)
def conforms : Bool :=
  r.describes (filesOn given) (r.checked (filesOn given)) texts
def twinConforms : Bool :=
  r.twinDescribes (filesOn given) (r.checked (filesOn given)) texts texts'
end Readable.Room
