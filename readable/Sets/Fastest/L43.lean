-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok43 : block43.ok Z := by swift
theorem fits43 : fitsAt .short 43 && fitsAt .far 43 := by swift
theorem walks43 : walks 43 layer43 block43 := ⟨by swift, by swift, by swift⟩
end Fastest
