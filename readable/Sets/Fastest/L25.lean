-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok25 : block25.ok Z := by swift
theorem fits25 : fitsAt .short 25 && fitsAt .far 25 := by swift
theorem walks25 : walks 25 layer25 block25 := ⟨by swift, by swift, by swift⟩
end Fastest
