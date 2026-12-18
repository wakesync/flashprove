-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Protocol.Verifier
import Sets.Hidden.Once
/- Where the weights lie. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM (Consts.placeData `Hidden "Sets/Hidden/places.txt" 3145728)
def Hidden.entries := Hidden.place.map Consts.Places.entry
open Readable in
def Sets.Hidden.laid : KL.Bridge.Layout := ⟨[], [_root_.Hidden.entries ++ @guardLaid (_root_.Hidden.onceClass.outline Menu.allChannels)]⟩
