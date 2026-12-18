-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Layer
open Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
theorem layer40 : layer 40 := by swift
theorem layer41 : layer 41 := by swift
theorem layer42 : layer 42 := by swift
theorem layer43 : layer 43 := by swift
end Fastest256K
