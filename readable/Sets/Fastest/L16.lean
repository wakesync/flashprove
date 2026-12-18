-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok16 : block16.ok Z := by swift
theorem fits16 : fitsAt .short 16 && fitsAt .far 16 := by swift
theorem walks16 : walks 16 layer16 block16 := ⟨by swift, by swift, by swift⟩
end Fastest
