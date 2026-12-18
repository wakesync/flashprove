-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok8 : block8.ok Z := by swift
theorem fits8 : fitsAt .short 8 && fitsAt .far 8 := by swift
theorem walks8 : walks 8 layer8 block8 := ⟨by swift, by swift, by swift⟩
end Fastest
