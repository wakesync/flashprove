-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok38 : block38.ok Z := by swift
theorem fits38 : fitsAt .short 38 && fitsAt .far 38 := by swift
theorem walks38 : walks 38 layer38 block38 := ⟨by swift, by swift, by swift⟩
end Fastest
