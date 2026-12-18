-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok39 : block39.ok Z := by swift
theorem fits39 : fitsAt .short 39 && fitsAt .far 39 := by swift
theorem walks39 : walks 39 layer39 block39 := ⟨by swift, by swift, by swift⟩
end Fastest
