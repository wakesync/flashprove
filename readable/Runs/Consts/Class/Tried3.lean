-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Class.Exp16
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts.Class
theorem tried24 : (List.range' (128 * 24) 128).all (triedAt exp16) := by swift
theorem tried25 : (List.range' (128 * 25) 128).all (triedAt exp16) := by swift
theorem tried26 : (List.range' (128 * 26) 128).all (triedAt exp16) := by swift
theorem tried27 : (List.range' (128 * 27) 128).all (triedAt exp16) := by swift
theorem tried28 : (List.range' (128 * 28) 128).all (triedAt exp16) := by swift
theorem tried29 : (List.range' (128 * 29) 128).all (triedAt exp16) := by swift
theorem tried30 : (List.range' (128 * 30) 128).all (triedAt exp16) := by swift
theorem tried31 : (List.range' (128 * 31) 128).all (triedAt exp16) := by swift
end Consts.Class
