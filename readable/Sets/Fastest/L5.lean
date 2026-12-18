-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok5 : block5.ok Z := by swift
theorem fits5 : fitsAt .short 5 && fitsAt .far 5 := by swift
theorem walks5 : walks 5 layer5 block5 := ⟨by swift, by swift, by swift⟩
end Fastest
