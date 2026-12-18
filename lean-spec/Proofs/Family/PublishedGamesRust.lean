-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.PublishedRust
import Proofs.Stated.PublishedGamesRust

open Statements
theorem Bridged.rustVerifierAcceptsNoMore [∀ n : Published, n.Expands] : delta% Stated.rustVerifierAcceptsNoMore := fun files keys => by
  have k := Bridged.rustVerifierAcceptsOnlyWhatPasses files keys
  simp only [List.map_const'] at k; exact k
