-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok32 : block32.ok Z := by swift
theorem fits32 : fitsAt .short 32 && fitsAt .far 32 := by swift
theorem walks32 : walks 32 layer32 block32 := ⟨by swift, by swift, by swift⟩
end Fastest
