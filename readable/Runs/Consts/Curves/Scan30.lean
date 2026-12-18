-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem scan30_00 : sigmoid30.1.scan 20 0 0 [(sigmoid30.2, 0, 1024)] := by swift
theorem scan30_10 : sigmoid30.1.scan 20 1 0 [(sigmoid30.2, 0, 1024)] := by swift
theorem scan30_01 : sigmoid30.1.scan 20 0 1 [(sigmoid30.2, 0, 1024)] := by swift
end Consts
