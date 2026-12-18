-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Layer
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
theorem layer16 : layer 16 := by swift
theorem layer17 : layer 17 := by swift
theorem layer18 : layer 18 := by swift
theorem layer19 : layer 19 := by swift
end Fastest256K
