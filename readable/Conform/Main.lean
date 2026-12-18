-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Conform.Command
def main (args : List String) : IO UInt32 := KL.Shell.start Readable.Conform.command args
