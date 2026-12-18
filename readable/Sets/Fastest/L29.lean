-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok29 : block29.ok Z := by swift
theorem fits29 : fitsAt .short 29 && fitsAt .far 29 := by swift
theorem walks29 : walks 29 layer29 block29 := ⟨by swift, by swift, by swift⟩
end Fastest
