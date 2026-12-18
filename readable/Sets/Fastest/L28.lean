-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok28 : block28.ok Z := by swift
theorem fits28 : fitsAt .short 28 && fitsAt .far 28 := by swift
theorem walks28 : walks 28 layer28 block28 := ⟨by swift, by swift, by swift⟩
end Fastest
