-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Turns.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem column32 : columnOk 500000 2048 8192 4197184 4197184 32 := by swift
theorem column33 : columnOk 500000 2048 8192 4197184 4197184 33 := by swift
theorem column34 : columnOk 500000 2048 8192 4197184 4197184 34 := by swift
theorem column35 : columnOk 500000 2048 8192 4197184 4197184 35 := by swift
theorem column36 : columnOk 500000 2048 8192 4197184 4197184 36 := by swift
theorem column37 : columnOk 500000 2048 8192 4197184 4197184 37 := by swift
theorem column38 : columnOk 500000 2048 8192 4197184 4197184 38 := by swift
theorem column39 : columnOk 500000 2048 8192 4197184 4197184 39 := by swift
end Consts
