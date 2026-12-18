-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok35 : block35.ok Z := by swift
theorem fits35 : fitsAt .short 35 && fitsAt .far 35 := by swift
theorem walks35 : walks 35 layer35 block35 := ⟨by swift, by swift, by swift⟩
end Fastest
