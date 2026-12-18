-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Spins.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem spun0 : spun 8192 rope 0 := by swift
theorem spun1 : spun 8192 rope 1 := by swift
theorem spun2 : spun 8192 rope 2 := by swift
theorem spun3 : spun 8192 rope 3 := by swift
theorem spun4 : spun 8192 rope 4 := by swift
theorem spun5 : spun 8192 rope 5 := by swift
theorem spun6 : spun 8192 rope 6 := by swift
theorem spun7 : spun 8192 rope 7 := by swift
end Consts
