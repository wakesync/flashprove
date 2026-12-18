-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceRooms
import Proofs.Framing.Source
import Proofs.Keyed.Serving

/-! The implementation's first step under given bytes, and what the provider then adds. -/

noncomputable section
namespace Proofs.Under
open KL KL.Final Proofs.Keyed

section
variable (setup : Setup) (b : Seal)
abbrev oneMade (h : Statements.Hash) : Stamps := (setup.outerUnder b).make.evaluate (Statements.ruledHash h)
abbrev oneMore (made : Stamps) : More := pasting (setup.outerUnder b) setup.kernel.hasIndex made
abbrev oneAdding {P : Statements.HolographicProtocol} (μ : P.BatchLayout → setup.Places) (h : Statements.Hash) := let b' := setup.stamped b (oneMade setup b h)
  adding (P := P) (setup.sealingUnder b') (setup.indexingUnder b') (.refl _) μ (oneMore setup b (oneMade setup b h)) (Statements.ruledHash h)
end

variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (b : rooms.Seal)
abbrev roomsMade (h : Statements.Hash) : Stamps := (rooms.outerUnder b).make.evaluate (Statements.ruledHash h)
abbrev roomsMore (made : Stamps) : More := pasting (rooms.outerUnder b) (rooms.setup 0).kernel.hasIndex made
abbrev roomsAdding {P : Statements.HolographicProtocol} (μ : P.BatchLayout → rooms.Places) (h : Statements.Hash) := let b' := rooms.stamped b (roomsMade rooms b h)
  adding (P := P) (rooms.sealingUnder b') (rooms.indexingUnder b') rooms.named μ (roomsMore rooms b (roomsMade rooms b h)) (Statements.ruledHash h)

end Proofs.Under
