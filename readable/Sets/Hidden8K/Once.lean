-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.ClassWords
import Lots.Places
import Sets.Hidden8K.Lineup
/- Where words and tiles lie. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM (Consts.wordsData `Hidden8 "Sets/Hidden8K")
run_cmd Lean.Elab.Command.liftCoreM do Consts.compiled `Hidden8 "spelt" ((← Consts.wordLines "Sets/Hidden8K").map (.map id (·.map (Consts.Places.list 7 id))))
def Hidden8.opened : List (String × List (List ℕ)) := spelt.map Consts.Places.lines
@[csimp] theorem Hidden8.opened_eq : wordLine = opened := (List.map_id _).symm.trans (by piecewise : wordLines.flatten.map id = spelts.flatten.map Consts.Places.lines)
def Hidden8.words : Readable.Choices := ⟨Hidden8.wordLine⟩
def Hidden8.onceClass := Consts.onceOf Hidden8.P Hidden8.words
