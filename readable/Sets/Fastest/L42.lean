-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok42 : block42.ok Z := by swift
theorem fits42 : fitsAt .short 42 && fitsAt .far 42 := by swift
theorem walks42 : walks 42 layer42 block42 := ⟨by swift, by swift, by swift⟩
end Fastest
