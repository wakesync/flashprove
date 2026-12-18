-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok37 : block37.ok Z := by swift
theorem fits37 : fitsAt .short 37 && fitsAt .far 37 := by swift
theorem walks37 : walks 37 layer37 block37 := ⟨by swift, by swift, by swift⟩
end Fastest
