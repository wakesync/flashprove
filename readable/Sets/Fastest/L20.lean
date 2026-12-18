-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok20 : block20.ok Z := by swift
theorem fits20 : fitsAt .short 20 && fitsAt .far 20 := by swift
theorem walks20 : walks 20 layer20 block20 := ⟨by swift, by swift, by swift⟩
end Fastest
