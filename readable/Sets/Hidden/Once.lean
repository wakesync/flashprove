-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.ClassWords
import Lots.Places
import Sets.Hidden.Lineup
/- Where words and tiles lie. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM (Consts.wordsData `Hidden "Sets/Hidden")
run_cmd Lean.Elab.Command.liftCoreM do Consts.compiled `Hidden "spelt" ((← Consts.wordLines "Sets/Hidden").map (.map id (·.map (Consts.Places.list 7 id))))
def Hidden.opened : List (String × List (List ℕ)) := spelt.map Consts.Places.lines
@[csimp] theorem Hidden.opened_eq : wordLine = opened := (List.map_id _).symm.trans (by piecewise : wordLines.flatten.map id = spelts.flatten.map Consts.Places.lines)
def Hidden.words : Readable.Choices := ⟨Hidden.wordLine⟩
def Hidden.onceClass := Consts.onceOf Hidden.P Hidden.words
