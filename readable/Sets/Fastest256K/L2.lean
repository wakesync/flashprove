-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Layer
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
theorem layer8 : layer 8 := by swift
theorem layer9 : layer 9 := by swift
theorem layer10 : layer 10 := by swift
theorem layer11 : layer 11 := by swift
end Fastest256K
