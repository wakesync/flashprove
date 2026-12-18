-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Z
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest
theorem ok26 : block26.ok Z := by swift
theorem fits26 : fitsAt .short 26 && fitsAt .far 26 := by swift
theorem walks26 : walks 26 layer26 block26 := ⟨by swift, by swift, by swift⟩
end Fastest
