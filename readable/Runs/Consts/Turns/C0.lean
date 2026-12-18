-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Turns.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem column0 : columnOk 500000 2048 8192 4197184 4197184 0 := by swift
theorem column1 : columnOk 500000 2048 8192 4197184 4197184 1 := by swift
theorem column2 : columnOk 500000 2048 8192 4197184 4197184 2 := by swift
theorem column3 : columnOk 500000 2048 8192 4197184 4197184 3 := by swift
theorem column4 : columnOk 500000 2048 8192 4197184 4197184 4 := by swift
theorem column5 : columnOk 500000 2048 8192 4197184 4197184 5 := by swift
theorem column6 : columnOk 500000 2048 8192 4197184 4197184 6 := by swift
theorem column7 : columnOk 500000 2048 8192 4197184 4197184 7 := by swift
end Consts
