-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Protocol.Verifier
import Sets.Hidden128K.Once
/- Where the weights lie. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM (Consts.placeData `Hidden128 "Sets/Hidden128K/places.txt" 4194304)
def Hidden128.entries := Hidden128.place.map Consts.Places.entry
open Readable in
def Sets.Hidden128K.laid : KL.Bridge.Layout := ⟨[], [_root_.Hidden128.entries ++ @guardLaid (_root_.Hidden128.onceClass.outline Menu.allChannels)]⟩
