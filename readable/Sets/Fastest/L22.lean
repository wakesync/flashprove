-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok22 : block22.ok Z := by swift
theorem fits22 : fitsAt .short 22 && fitsAt .far 22 := by swift
theorem walks22 : walks 22 layer22 block22 := ⟨by swift, by swift, by swift⟩
end Fastest
