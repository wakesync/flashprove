-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Curves.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem tried8 : (List.range' (128 * 8) 128).all (triedAt exp18) := by swift
theorem tried9 : (List.range' (128 * 9) 128).all (triedAt exp18) := by swift
theorem tried10 : (List.range' (128 * 10) 128).all (triedAt exp18) := by swift
theorem tried11 : (List.range' (128 * 11) 128).all (triedAt exp18) := by swift
end Consts
