-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem scan31_00 : sigmoid31.1.scan 21 0 0 [(sigmoid31.2, 0, 1024)] := by swift
theorem scan31_10 : sigmoid31.1.scan 21 1 0 [(sigmoid31.2, 0, 1024)] := by swift
theorem scan31_01 : sigmoid31.1.scan 21 0 1 [(sigmoid31.2, 0, 1024)] := by swift
end Consts
