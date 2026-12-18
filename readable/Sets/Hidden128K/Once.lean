-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.ClassWords
import Lots.Places
import Sets.Hidden128K.Lineup
/- Where words and tiles lie. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM (Consts.wordsData `Hidden128 "Sets/Hidden128K")
run_cmd Lean.Elab.Command.liftCoreM do Consts.compiled `Hidden128 "spelt" ((← Consts.wordLines "Sets/Hidden128K").map (.map id (·.map (Consts.Places.list 7 id))))
def Hidden128.opened : List (String × List (List ℕ)) := spelt.map Consts.Places.lines
@[csimp] theorem Hidden128.opened_eq : wordLine = opened := (List.map_id _).symm.trans (by piecewise : wordLines.flatten.map id = spelts.flatten.map Consts.Places.lines)
def Hidden128.words : Readable.Choices := ⟨Hidden128.wordLine⟩
def Hidden128.onceClass := Consts.onceOf Hidden128.P Hidden128.words
