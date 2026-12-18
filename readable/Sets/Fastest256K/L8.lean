-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Layer
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
theorem layer32 : layer 32 := by swift
theorem layer33 : layer 33 := by swift
theorem layer34 : layer 34 := by swift
theorem layer35 : layer 35 := by swift
end Fastest256K
