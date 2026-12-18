-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Spins.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem spun16 : spun 8192 rope 16 := by swift
theorem spun17 : spun 8192 rope 17 := by swift
theorem spun18 : spun 8192 rope 18 := by swift
theorem spun19 : spun 8192 rope 19 := by swift
theorem spun20 : spun 8192 rope 20 := by swift
theorem spun21 : spun 8192 rope 21 := by swift
theorem spun22 : spun 8192 rope 22 := by swift
theorem spun23 : spun 8192 rope 23 := by swift
end Consts
