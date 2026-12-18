-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem tried12 : (List.range' (128 * 12) 128).all (triedAt exp18) := by swift
theorem tried13 : (List.range' (128 * 13) 128).all (triedAt exp18) := by swift
theorem tried14 : (List.range' (128 * 14) 128).all (triedAt exp18) := by swift
theorem tried15 : (List.range' (128 * 15) 128).all (triedAt exp18) := by swift
end Consts
