-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecGates.lean: the entries of weights that rules read under their masks and switches. -/
import KL.SpecMask
namespace KL.Spec
open Finset Function
def Nm.gate (n : Nm) : Bool := n.kind = .weight ∧ (n.key.startsWith "mask/" ∨ n.key.startsWith "live/")
abbrev Gates := List (Nm × List Ix)
def Ex.gates : Ex → Gates | .leaf n ixs => if n.gate then [(n, ixs)] else [] | .mul a b => a.gates ++ b.gates | _ => []
/-- Each weight with the gates that multiply it. -/
def Ex.behind (up : Gates) : Ex → List (Nm × List Ix × Gates)
  | .leaf n ixs => if n.kind = .weight then [(n, ixs, up)] else []
  | .add a b => a.behind up ++ b.behind up
  | .mul a b => a.behind up ++ b.behind (a.gates ++ up)
  | .sum v a => a.behind (up.filter fun g => v ∉ (Ex.leaf g.1 g.2).free)
  | _ => []
def Gates.Open (w : Tensors) (e : Env) (up : Gates) : Prop := ∀ g ∈ up, w g.1.layer g.1.key (vals e g.2) ≠ 0
/-- A rule reads this entry, with all its gates open. -/
def Rules.Reads (R : Rules) (w : Tensors) (n : Nm) (l : List ℕ) : Prop := ∃ q ∈ R.zero.flatMap (·.behind []), q.1 = n ∧ ∃ e, Ok e ∧ vals e q.2.1 = l ∧ q.2.2.Open w e
end KL.Spec
