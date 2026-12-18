-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem tried0 : (List.range' (128 * 0) 128).all (triedAt exp18) := by swift
theorem tried1 : (List.range' (128 * 1) 128).all (triedAt exp18) := by swift
theorem tried2 : (List.range' (128 * 2) 128).all (triedAt exp18) := by swift
theorem tried3 : (List.range' (128 * 3) 128).all (triedAt exp18) := by swift
end Consts
