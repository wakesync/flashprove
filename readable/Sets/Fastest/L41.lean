-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok41 : block41.ok Z := by swift
theorem fits41 : fitsAt .short 41 && fitsAt .far 41 := by swift
theorem walks41 : walks 41 layer41 block41 := ⟨by swift, by swift, by swift⟩
end Fastest
