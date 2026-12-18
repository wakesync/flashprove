-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok45 : block45.ok Z := by swift
theorem fits45 : fitsAt .short 45 && fitsAt .far 45 := by swift
theorem walks45 : walks 45 layer45 block45 := ⟨by swift, by swift, by swift⟩
end Fastest
