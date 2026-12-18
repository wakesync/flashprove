-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok2 : block2.ok Z := by swift
theorem fits2 : fitsAt .short 2 && fitsAt .far 2 := by swift
theorem walks2 : walks 2 layer2 block2 := ⟨by swift, by swift, by swift⟩
end Fastest
