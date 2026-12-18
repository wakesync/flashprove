-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGamesTwins
import Proofs.Bridge.Names
import Proofs.Bridge.Compiler
import Proofs.Bridge.Stated.Rust
import Proofs.Stated.PublishedGamesRust
/-! The earlier statement on the Rust verifier follows from that of the page. -/
namespace Statements
theorem Back.rustVerifierAcceptsNoMore (k : Surface.New.rustVerifierAcceptsNoMore) (k' : Surface.New.rustVerifierComparesNoMore) : Stated.rustVerifierAcceptsNoMore := fun files keys =>
  ⟨fun n i => by obtain ⟨n, rfl⟩ := Surface.ProtocolName.old_onto n; obtain ⟨read, -, k⟩ := k files n i
                 refine ⟨(read keys).1, (read keys).2.1, (read keys).2.2, fun layout C π l l' m => ?_, fun C s => ?_⟩; swap
                 · have := (k keys).2 C s; rw [← Bridge.accepts_as _ .weights, ← Bridge.accepts_as _ .safeguard]; exact this
                 obtain ⟨p, w, g, b, a, yes, ⟨⟩⟩ := m
                 exact (k keys).1 _ _ _ ⟨_, _, _⟩ _ _ ⟨p, w, g, b, a, yes, rfl⟩,
    fun n => by obtain ⟨n, rfl⟩ := Surface.ProtocolName.old_onto n; obtain ⟨read, -, k⟩ := k' files n
                refine ⟨read keys, fun C M r ⟨x, y, D, z, s⟩ o m => ?_⟩
                obtain rfl : D = M := by obtain ⟨p, own, root, b, a, yes, ⟨⟩, -⟩ := m; rfl
                exact k keys C D r ⟨x, y, z⟩ (s, o) m⟩
end Statements
