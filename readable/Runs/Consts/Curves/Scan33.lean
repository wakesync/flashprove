-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem scan33_00 : sigmoid33.1.scan 23 0 0 [(sigmoid33.2, 0, 1024)] := by swift
theorem scan33_10 : sigmoid33.1.scan 23 1 0 [(sigmoid33.2, 0, 1024)] := by swift
theorem scan33_01 : sigmoid33.1.scan 23 0 1 [(sigmoid33.2, 0, 1024)] := by swift
end Consts
