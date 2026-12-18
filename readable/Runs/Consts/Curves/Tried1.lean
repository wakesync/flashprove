-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem tried4 : (List.range' (128 * 4) 128).all (triedAt exp18) := by swift
theorem tried5 : (List.range' (128 * 5) 128).all (triedAt exp18) := by swift
theorem tried6 : (List.range' (128 * 6) 128).all (triedAt exp18) := by swift
theorem tried7 : (List.range' (128 * 7) 128).all (triedAt exp18) := by swift
end Consts
