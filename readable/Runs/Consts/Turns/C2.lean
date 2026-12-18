-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Turns.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem column16 : columnOk 500000 2048 8192 4197184 4197184 16 := by swift
theorem column17 : columnOk 500000 2048 8192 4197184 4197184 17 := by swift
theorem column18 : columnOk 500000 2048 8192 4197184 4197184 18 := by swift
theorem column19 : columnOk 500000 2048 8192 4197184 4197184 19 := by swift
theorem column20 : columnOk 500000 2048 8192 4197184 4197184 20 := by swift
theorem column21 : columnOk 500000 2048 8192 4197184 4197184 21 := by swift
theorem column22 : columnOk 500000 2048 8192 4197184 4197184 22 := by swift
theorem column23 : columnOk 500000 2048 8192 4197184 4197184 23 := by swift
end Consts
