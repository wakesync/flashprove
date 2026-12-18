-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Turns.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem column8 : columnOk 500000 2048 8192 4197184 4197184 8 := by swift
theorem column9 : columnOk 500000 2048 8192 4197184 4197184 9 := by swift
theorem column10 : columnOk 500000 2048 8192 4197184 4197184 10 := by swift
theorem column11 : columnOk 500000 2048 8192 4197184 4197184 11 := by swift
theorem column12 : columnOk 500000 2048 8192 4197184 4197184 12 := by swift
theorem column13 : columnOk 500000 2048 8192 4197184 4197184 13 := by swift
theorem column14 : columnOk 500000 2048 8192 4197184 4197184 14 := by swift
theorem column15 : columnOk 500000 2048 8192 4197184 4197184 15 := by swift
end Consts
