-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok46 : block46.ok Z := by swift
theorem fits46 : fitsAt .short 46 && fitsAt .far 46 := by swift
theorem walks46 : walks 46 layer46 block46 := ⟨by swift, by swift, by swift⟩
end Fastest
