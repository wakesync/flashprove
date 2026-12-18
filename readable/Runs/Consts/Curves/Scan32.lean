-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem scan32_00 : sigmoid32.1.scan 22 0 0 [(sigmoid32.2, 0, 1024)] := by swift
theorem scan32_10 : sigmoid32.1.scan 22 1 0 [(sigmoid32.2, 0, 1024)] := by swift
theorem scan32_01 : sigmoid32.1.scan 22 0 1 [(sigmoid32.2, 0, 1024)] := by swift
end Consts
