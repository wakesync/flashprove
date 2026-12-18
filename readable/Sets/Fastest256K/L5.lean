-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Layer
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
theorem layer20 : layer 20 := by swift
theorem layer21 : layer 21 := by swift
theorem layer22 : layer 22 := by swift
theorem layer23 : layer 23 := by swift
end Fastest256K
