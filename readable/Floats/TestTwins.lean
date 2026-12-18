-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the test of advice. -/
import Prover.FloatsTest
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset
namespace Mod
inheritM Run.rows Run.n Run.place Run.number Section.runs Section.size Section.signed Section.chunks Page.firsts Page.table
variable [Setting] {ω : World}
@[denM] theorem den_runArray {a : Run} {b} : den ω a b → den ω a.x (.of b.x) := fun h => den_of h.1
twinM Leaf.numbered Section.residue Page.offset Page.point Page.over Page.lateTest
def heldTest (y : List LeafV × LeafV × LeafV) := (y.1.map (·.held), y.2.1.held, y.2.2.held)
end Mod
variable [Setting] {ω : World}
def lateTest (x : Page.V) : V (List LeafV × LeafV × LeafV) :=
  V.modulo x.q fun n => letI := lateAt x.q n; Mod.heldTest <$> Mod.Page.lateTest.V x
@[den] theorem den_lateTest {a : Page} {b} : den ω a b → den ω (modulo a.q a.lateTest) (lateTest b) := fun h =>
  den_modulo h.1 fun n => letI := lateAt b.q n; Mod.returns _ (Mod.Page.lateTest.den _ le_rfl _ _ h) fun _ _ _ g =>
    ⟨List.forall₂_map_right_iff.2 (g.1.imp fun _ _ => And.left), g.2.1.1, g.2.2.1⟩
twin Page.atPoint Page.test
end Readable.Direct
