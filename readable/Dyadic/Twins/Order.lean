-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the tests on the order of stages. -/
import Dyadic.Twins.Schedule
import Direct.Twins.BinaryRoot
noncomputable section
namespace Readable.Direct.Dy
open Readable.Bfloat Bfloat List
variable [Setting] {ω : World}
def Atom.V.named (a : Atom.V) : Bool := a.kind.casesOn (fun _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false) (fun _ => true)
  (fun _ => false) false (fun _ _ => false) fun _ _ _ _ _ => false
def Bfloat.blind.V (all : List Site.V) : ℕ → List TermV → Bool
  | 0, _ => false
  | fuel + 1, terms => terms.all (·.factors.all fun f => all.all (fun x => x.table.table.hashed ∨ Site.id.V x ∉ f.1.reads) ||
    all.any (fun x => [x.value, x.highest, x.masked].any (· == f.1)) || f.1.named && V all fuel f.1.parts)
@[denD] theorem den_blind {a b n} (h : den ω a b) : den ω (blind a n) (blind.V b n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ => rfl
  | succ n ih =>
    intro ω' le s t g; replace h := Sem.mono le h; replace ih := Sem.mono le ih
    rw [blind, blind.V]; generalize blind a n = x at ih ⊢; unfold Atom.V.named; show den _ _ _; twinD
inheritD Table.asHashed
twinD Site.inOrder Ruled.decodes Plan.follows
variable [Bfloat]
def Bfloat.inOrder.V (all : List Site.V) (weights integers rooted loose : List ℕ) : List Plan.V → Bool
  | [] => rooted ++ loose = []
  | x :: later => Plan.follows.V x all weights integers rooted loose && V all weights integers x.stays x.loose later
@[denD] theorem den_inOrder {a b w i r l ps qs} (h : den ω a b) (g : den ω ps qs) : den ω (inOrder a w i r l ps) (inOrder.V b w i r l qs) := by
  induction g generalizing r l with
  | nil => rfl
  | @cons x y _ _ e _ ih =>
    have : den ω (x.follows a w i r l) (Plan.follows.V y b w i r l) := by twinD
    rw [inOrder, inOrder.V, den_eq this, den_eq (Plan.stays.den e), den_eq (Plan.loose.den e), den_eq ih]; rfl
twinD wellPlanned
end Readable.Direct.Dy
