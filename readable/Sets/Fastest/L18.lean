-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok18 : block18.ok Z := by swift
theorem fits18 : fitsAt .short 18 && fitsAt .far 18 := by swift
theorem walks18 : walks 18 layer18 block18 := ⟨by swift, by swift, by swift⟩
end Fastest
