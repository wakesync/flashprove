-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok19 : block19.ok Z := by swift
theorem fits19 : fitsAt .short 19 && fitsAt .far 19 := by swift
theorem walks19 : walks 19 layer19 block19 := ⟨by swift, by swift, by swift⟩
end Fastest
