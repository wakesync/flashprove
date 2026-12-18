-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok33 : block33.ok Z := by swift
theorem fits33 : fitsAt .short 33 && fitsAt .far 33 := by swift
theorem walks33 : walks 33 layer33 block33 := ⟨by swift, by swift, by swift⟩
end Fastest
