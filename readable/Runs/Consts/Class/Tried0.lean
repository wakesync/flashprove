-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Exp16
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts.Class
theorem tried0 : (List.range' (128 * 0) 128).all (triedAt exp16) := by swift
theorem tried1 : (List.range' (128 * 1) 128).all (triedAt exp16) := by swift
theorem tried2 : (List.range' (128 * 2) 128).all (triedAt exp16) := by swift
theorem tried3 : (List.range' (128 * 3) 128).all (triedAt exp16) := by swift
theorem tried4 : (List.range' (128 * 4) 128).all (triedAt exp16) := by swift
theorem tried5 : (List.range' (128 * 5) 128).all (triedAt exp16) := by swift
theorem tried6 : (List.range' (128 * 6) 128).all (triedAt exp16) := by swift
theorem tried7 : (List.range' (128 * 7) 128).all (triedAt exp16) := by swift
end Consts.Class
