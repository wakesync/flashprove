-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok23 : block23.ok Z := by swift
theorem fits23 : fitsAt .short 23 && fitsAt .far 23 := by swift
theorem walks23 : walks 23 layer23 block23 := ⟨by swift, by swift, by swift⟩
end Fastest
