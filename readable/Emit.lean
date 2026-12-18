-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The program emit. -/
import Emit.Run
import Present
open Readable

def main (args : List String) : IO UInt32 := do
  IO.Process.forceExit (← KL.Shell.start (Emit.run (Emit.among present)) args).toUInt8
