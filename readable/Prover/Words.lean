-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The words of a class's prover lie in the model's rows (Kept.words, in Direct/TilesWords). -/
import Direct.TilesWords
import Protocol.Hiding.Batch
noncomputable section
namespace Readable
def Menu.Class.wordsIn (K : Menu.Class) (Y : Menu.Shapes) (u : Direct.Values) : Direct.Values :=
  (K.once.laid Y).2.2.words 8 (2 ^ 25) K.share u
end Readable
