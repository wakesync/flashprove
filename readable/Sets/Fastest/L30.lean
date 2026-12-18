-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok30 : block30.ok Z := by swift
theorem fits30 : fitsAt .short 30 && fitsAt .far 30 := by swift
theorem walks30 : walks 30 layer30 block30 := ⟨by swift, by swift, by swift⟩
end Fastest
