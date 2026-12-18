-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok27 : block27.ok Z := by swift
theorem fits27 : fitsAt .short 27 && fitsAt .far 27 := by swift
theorem walks27 : walks 27 layer27 block27 := ⟨by swift, by swift, by swift⟩
end Fastest
