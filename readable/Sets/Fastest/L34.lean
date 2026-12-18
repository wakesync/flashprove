-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok34 : block34.ok Z := by swift
theorem fits34 : fitsAt .short 34 && fitsAt .far 34 := by swift
theorem walks34 : walks 34 layer34 block34 := ⟨by swift, by swift, by swift⟩
end Fastest
