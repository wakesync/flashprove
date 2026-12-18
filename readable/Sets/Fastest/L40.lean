-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok40 : block40.ok Z := by swift
theorem fits40 : fitsAt .short 40 && fitsAt .far 40 := by swift
theorem walks40 : walks 40 layer40 block40 := ⟨by swift, by swift, by swift⟩
end Fastest
