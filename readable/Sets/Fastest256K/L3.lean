-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Layer
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
theorem layer12 : layer 12 := by swift
theorem layer13 : layer 13 := by swift
theorem layer14 : layer 14 := by swift
theorem layer15 : layer 15 := by swift
end Fastest256K
