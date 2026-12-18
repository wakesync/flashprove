-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok31 : block31.ok Z := by swift
theorem fits31 : fitsAt .short 31 && fitsAt .far 31 := by swift
theorem walks31 : walks 31 layer31 block31 := ⟨by swift, by swift, by swift⟩
end Fastest
