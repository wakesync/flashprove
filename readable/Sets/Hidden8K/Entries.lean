-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Protocol.Verifier
import Sets.Hidden8K.Once
/- Where the weights lie. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM (Consts.placeData `Hidden8 "Sets/Hidden8K/places.txt" 4194304)
def Hidden8.entries := Hidden8.place.map Consts.Places.entry
open Readable in
def Sets.Hidden8K.laid : KL.Bridge.Layout := ⟨[], [_root_.Hidden8.entries ++ @guardLaid (_root_.Hidden8.onceClass.outline Menu.allChannels)]⟩
