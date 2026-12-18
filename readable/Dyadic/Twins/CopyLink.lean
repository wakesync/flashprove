-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of linkOf, on the states of the claim over the prime. -/
import Dyadic.ToP
import Direct.Twins.CopyLink
noncomputable section
namespace Readable.Direct.Dy
inherit_typeD Oracles IndexState Folded Queries QueryState
inheritD Queries.toFolded Queries.g Folded.sides QueryState.queries
variable [Setting] {ω : World}
@[denD] theorem den_picks {q : Queries} {r} (h : den ω q r) : den ω q.picks (r.picks.map (.map id .of)) :=
  List.forall₂_map_right_iff.2 ((Queries.picks.den h).imp fun _ _ e => ⟨e.1, den_of e.2⟩)
@[denD] theorem den_linked {s : QueryState} {t a b} (h : den ω s t) (g : den ω a b) :
    den ω { s with links := a :: s.links } { t with links := b.toP :: t.links } := ⟨h.1, h.2.1, h.2.2.1, .cons (den_atomP g) h.2.2.2.1, trivial⟩
twinD queriesOf Grid.parted Grid.shared Grid.drawn linkOf
end Readable.Direct.Dy
