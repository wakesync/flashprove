-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem tried16 : (List.range' (128 * 16) 128).all (triedAt exp18) := by swift
theorem tried17 : (List.range' (128 * 17) 128).all (triedAt exp18) := by swift
theorem tried18 : (List.range' (128 * 18) 128).all (triedAt exp18) := by swift
theorem tried19 : (List.range' (128 * 19) 128).all (triedAt exp18) := by swift
end Consts
