-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok10 : block10.ok Z := by swift
theorem fits10 : fitsAt .short 10 && fitsAt .far 10 := by swift
theorem walks10 : walks 10 layer10 block10 := ⟨by swift, by swift, by swift⟩
end Fastest
