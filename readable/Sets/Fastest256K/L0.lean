-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Layer
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
theorem layer0 : layer 0 := by swift
theorem layer1 : layer 1 := by swift
theorem layer2 : layer 2 := by swift
theorem layer3 : layer 3 := by swift
end Fastest256K
