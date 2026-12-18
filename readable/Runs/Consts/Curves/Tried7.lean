-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem tried28 : (List.range' (128 * 28) 128).all (triedAt exp18) := by swift
theorem tried29 : (List.range' (128 * 29) 128).all (triedAt exp18) := by swift
theorem tried30 : (List.range' (128 * 30) 128).all (triedAt exp18) := by swift
theorem tried31 : (List.range' (128 * 31) 128).all (triedAt exp18) := by swift
end Consts
