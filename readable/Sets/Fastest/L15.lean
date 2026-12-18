-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok15 : block15.ok Z := by swift
theorem fits15 : fitsAt .short 15 && fitsAt .far 15 := by swift
theorem walks15 : walks 15 layer15 block15 := ⟨by swift, by swift, by swift⟩
end Fastest
