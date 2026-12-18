-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok13 : block13.ok Z := by swift
theorem fits13 : fitsAt .short 13 && fitsAt .far 13 := by swift
theorem walks13 : walks 13 layer13 block13 := ⟨by swift, by swift, by swift⟩
end Fastest
