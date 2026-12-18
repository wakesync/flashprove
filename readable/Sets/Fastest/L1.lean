-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok1 : block1.ok Z := by swift
theorem fits1 : fitsAt .short 1 && fitsAt .far 1 := by swift
theorem walks1 : walks 1 layer1 block1 := ⟨by swift, by swift, by swift⟩
end Fastest
