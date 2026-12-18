-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesTwins
import Proofs.Bridge.RustKeys
import Proofs.Bridge.Compiler
import Proofs.Bridge.Stated.Rust
/-! The page's theorem on the Rust verifier. -/
open Statements Statements.Surface
theorem Bridge.rustVerifierAcceptsNoMore : delta% New.rustVerifierAcceptsNoMore := fun files n i => (Statements.Bridge.rustCalls files n.old i).imp fun _ k =>
  ⟨k.1.new, fun keys => ⟨fun layout C C' π => (k.2 keys).1 layout C ⟨π.weights, π.safeguard, C', π.batch, []⟩, fun C s => by
    have := (k.2 keys).2 C s; rw [← Statements.Bridge.accepts_as _ .weights, ← Statements.Bridge.accepts_as _ .safeguard] at this; exact this⟩⟩
theorem Bridge.rustVerifierComparesNoMore : delta% New.rustVerifierComparesNoMore := fun files n => (Statements.Bridge.rustTwins files n.old).imp fun _ k =>
  ⟨fun C M r π part => k.1 C M r ⟨π.weights, π.safeguard, M, π.batch, part.1⟩ part.2, fun keys C M r π part => k.2 keys C M r ⟨π.weights, π.safeguard, M, π.batch, part.1⟩ part.2⟩
