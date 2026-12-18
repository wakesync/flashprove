-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem scan29_00 : sigmoid29.1.scan 19 0 0 [(sigmoid29.2, 0, 1024)] := by swift
theorem scan29_10 : sigmoid29.1.scan 19 1 0 [(sigmoid29.2, 0, 1024)] := by swift
theorem scan29_01 : sigmoid29.1.scan 19 0 1 [(sigmoid29.2, 0, 1024)] := by swift
theorem weights_18 : exp18.weights = weights18 := by swift
end Consts
