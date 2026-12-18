-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok9 : block9.ok Z := by swift
theorem fits9 : fitsAt .short 9 && fitsAt .far 9 := by swift
theorem walks9 : walks 9 layer9 block9 := ⟨by swift, by swift, by swift⟩
end Fastest
