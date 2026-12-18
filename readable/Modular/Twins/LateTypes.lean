-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a late claim means modulo q. -/
import Modular.Floor
import Modular.Twins.Draws
import Modular.FromDy
import Floats.Carried
noncomputable section
namespace Readable.Direct.Mod
instance [Setting] : Sem Unseen (Tabs Direct.F → Direct.Values) := .of _
@[denM] theorem den_unseen [Setting] {ω} : den ω Unseen.mk 0 := trivial
twin_structureM LateSum
variable [Setting]
structure Carried.V where (x : Dy.Atom.V) (a b : LeafV × Axes) (number : Number)
structure LateClaim.V extends toLateSum : LateSum.V where (named : List Dy.Atom.V) (carried : List Carried.V) (next : Number) (left : List LeafV)
instance : Sem Readable.Carried Carried.V := ⟨fun ω u v => Sem.den ω (u.x, u.a, u.b, u.number) (v.x, v.a, v.b, v.number), Sem.mono⟩
instance : Sem Readable.LateClaim LateClaim.V :=
  ⟨fun ω u v => Sem.den ω (u.toLateSum, u.named, u.carried, u.next, u.left) (v.toLateSum, v.named, v.carried, v.next, v.left), Sem.mono⟩
variable {ω : World} {y : Readable.Carried} {y' : Carried.V} {x : Readable.LateClaim} {x' : LateClaim.V}
@[denM] theorem Carried.mk.den {a b c d a' b' c' d'} : Sem.den ω a a' → Sem.den ω b b' → Sem.den ω c c' → Sem.den ω d d' →
    Sem.den ω (Readable.Carried.mk a b c d) ⟨a', b', c', d'⟩ := fun a b c d => ⟨a, b, c, d⟩
@[denM] theorem Carried.x.den : Sem.den ω y y' → Sem.den ω y.x y'.x := (·.1)
@[denM] theorem Carried.a.den : Sem.den ω y y' → Sem.den ω y.a y'.a := (·.2.1)
@[denM] theorem Carried.b.den : Sem.den ω y y' → Sem.den ω y.b y'.b := (·.2.2.1)
@[denM] theorem Carried.number.den : Sem.den ω y y' → Sem.den ω y.number y'.number := (·.2.2.2)
@[denM] theorem LateClaim.mk.den {a b c d e a' b' c' d' e'} : Sem.den ω a a' → Sem.den ω b b' → Sem.den ω c c' → Sem.den ω d d' → Sem.den ω e e' →
    Sem.den ω (Readable.LateClaim.mk a b c d e) ⟨a', b', c', d', e'⟩ := fun a b c d e => ⟨a, b, c, d, e⟩
@[denM] theorem LateClaim.toLateSum.den : Sem.den ω x x' → Sem.den ω x.toLateSum x'.toLateSum := (·.1)
@[denM] theorem LateClaim.named.den : Sem.den ω x x' → Sem.den ω x.named x'.named := (·.2.1)
@[denM] theorem LateClaim.carried.den : Sem.den ω x x' → Sem.den ω x.carried x'.carried := (·.2.2.1)
@[denM] theorem LateClaim.next.den : Sem.den ω x x' → Sem.den ω x.next x'.next := (·.2.2.2.1)
@[denM] theorem LateClaim.left.den : Sem.den ω x x' → Sem.den ω x.left x'.left := (·.2.2.2.2)
end Readable.Direct.Mod
