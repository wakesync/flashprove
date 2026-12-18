-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok36 : block36.ok Z := by swift
theorem fits36 : fitsAt .short 36 && fitsAt .far 36 := by swift
theorem walks36 : walks 36 layer36 block36 := ⟨by swift, by swift, by swift⟩
end Fastest
