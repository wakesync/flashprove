-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok24 : block24.ok Z := by swift
theorem fits24 : fitsAt .short 24 && fitsAt .far 24 := by swift
theorem walks24 : walks 24 layer24 block24 := ⟨by swift, by swift, by swift⟩
end Fastest
