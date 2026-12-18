-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- MODULE=NAME lean tools/Replay.lean, called by check.sh: leanchecker's replay of one module. -/
import LeanChecker
#eval show IO Unit from do
  let some name ← IO.getEnv "MODULE" | throw (IO.userError "no MODULE")
  unsafe replayFromImports name.toName
  IO.println s!"replayed {name}"
