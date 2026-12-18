-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok44 : block44.ok Z := by swift
theorem fits44 : fitsAt .short 44 && fitsAt .far 44 := by swift
theorem walks44 : walks 44 layer44 block44 := ⟨by swift, by swift, by swift⟩
end Fastest
