-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok14 : block14.ok Z := by swift
theorem fits14 : fitsAt .short 14 && fitsAt .far 14 := by swift
theorem walks14 : walks 14 layer14 block14 := ⟨by swift, by swift, by swift⟩
end Fastest
