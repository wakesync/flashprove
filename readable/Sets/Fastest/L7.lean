-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok7 : block7.ok Z := by swift
theorem fits7 : fitsAt .short 7 && fitsAt .far 7 := by swift
theorem walks7 : walks 7 layer7 block7 := ⟨by swift, by swift, by swift⟩
end Fastest
