-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok21 : block21.ok Z := by swift
theorem fits21 : fitsAt .short 21 && fitsAt .far 21 := by swift
theorem walks21 : walks 21 layer21 block21 := ⟨by swift, by swift, by swift⟩
end Fastest
