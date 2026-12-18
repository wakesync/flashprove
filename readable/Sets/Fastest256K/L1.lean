-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Layer
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
theorem layer4 : layer 4 := by swift
theorem layer5 : layer 5 := by swift
theorem layer6 : layer 6 := by swift
theorem layer7 : layer 7 := by swift
end Fastest256K
