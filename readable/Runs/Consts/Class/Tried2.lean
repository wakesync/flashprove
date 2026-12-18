-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Exp16
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts.Class
theorem tried16 : (List.range' (128 * 16) 128).all (triedAt exp16) := by swift
theorem tried17 : (List.range' (128 * 17) 128).all (triedAt exp16) := by swift
theorem tried18 : (List.range' (128 * 18) 128).all (triedAt exp16) := by swift
theorem tried19 : (List.range' (128 * 19) 128).all (triedAt exp16) := by swift
theorem tried20 : (List.range' (128 * 20) 128).all (triedAt exp16) := by swift
theorem tried21 : (List.range' (128 * 21) 128).all (triedAt exp16) := by swift
theorem tried22 : (List.range' (128 * 22) 128).all (triedAt exp16) := by swift
theorem tried23 : (List.range' (128 * 23) 128).all (triedAt exp16) := by swift
end Consts.Class
