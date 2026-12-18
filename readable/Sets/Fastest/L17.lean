-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok17 : block17.ok Z := by swift
theorem fits17 : fitsAt .short 17 && fitsAt .far 17 := by swift
theorem walks17 : walks 17 layer17 block17 := ⟨by swift, by swift, by swift⟩
end Fastest
