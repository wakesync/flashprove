-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok3 : block3.ok Z := by swift
theorem fits3 : fitsAt .short 3 && fitsAt .far 3 := by swift
theorem walks3 : walks 3 layer3 block3 := ⟨by swift, by swift, by swift⟩
end Fastest
