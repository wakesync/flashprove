-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok12 : block12.ok Z := by swift
theorem fits12 : fitsAt .short 12 && fitsAt .far 12 := by swift
theorem walks12 : walks 12 layer12 block12 := ⟨by swift, by swift, by swift⟩
end Fastest
