-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.Published

/-! The indexer's keys of the published protocols. -/

open Proofs Statements in
theorem Bridged.publishedKeysPass [∀ n : Statements.Published, n.Expands] : delta% Statements.Stated.publishedKeysPass := fun files => letI : Statements.Aux := ⟨files⟩; fun n => by
  rw [show (publishedProtocols files).protocol n = _ from realized.protocol n]; exact (realized.closed n).makesKeys.1
