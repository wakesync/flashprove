-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok6 : block6.ok Z := by swift
theorem fits6 : fitsAt .short 6 && fitsAt .far 6 := by swift
theorem walks6 : walks 6 layer6 block6 := ⟨by swift, by swift, by swift⟩
end Fastest
