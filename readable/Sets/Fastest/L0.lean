-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok0 : block0.ok Z := by swift
theorem fits0 : fitsAt .short 0 && fitsAt .far 0 := by swift
theorem walks0 : walks 0 layer0 block0 := ⟨by swift, by swift, by swift⟩
end Fastest
