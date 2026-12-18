-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.BondMain
def main (args : List String) : IO UInt32 := do
  let code ← KL.Bond.main args
  (← IO.getStdout).flush
  IO.Process.forceExit code.toUInt8
