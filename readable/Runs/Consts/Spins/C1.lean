-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Spins.Base
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Consts
theorem spun8 : spun 8192 rope 8 := by swift
theorem spun9 : spun 8192 rope 9 := by swift
theorem spun10 : spun 8192 rope 10 := by swift
theorem spun11 : spun 8192 rope 11 := by swift
theorem spun12 : spun 8192 rope 12 := by swift
theorem spun13 : spun 8192 rope 13 := by swift
theorem spun14 : spun 8192 rope 14 := by swift
theorem spun15 : spun 8192 rope 15 := by swift
end Consts
