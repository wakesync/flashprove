-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the late claim, and their values over the prime. -/
import Prover.Modular.Late
noncomputable section
namespace Readable
def aloofPlain := delta% @aloof LateClaim
namespace Direct.Mod
open Finset
variable [Setting]
variable {ω : World}
abbrev Taking := LateClaim.V → List (TermV × ℕ × ℕ) → FV LateClaim.V
instance : Sem Lead (FV Taking) := ⟨fun ω a => den ω a.run, Sem.mono⟩
@[denM] theorem den_lead {a : Lead} {b} : den ω a b → den ω a.run b := id
@[denM] theorem den_mkLead {a b n r h} : den ω a b → den ω (Lead.mk a n r h : Lead) b := id
/-- Numbers that return are kept beside the tables. -/
def kept (θ : Tabs F) (y : Number) (l : List ℕ) : F := θ (y.sheet.number.pair y.key) (y.place :: l)
twinM weightsOver onNumber Carried.join weightsOnValues onPlaces sameWeights claimsOn claimsOnTables LateClaim.addMatrix Lead.plain descendLate aloofPlain
@[denM] theorem den_aloof : den ω (@aloof LateClaim) aloofPlain.V := aloofPlain.den
twinM lateSteps
def LateSum.V.out (x : LateSum.V) : Readable.LateSum.V :=
  { x with q := x.q.held, phi := x.phi.held, tables := x.tables.map (.map (·.held) (.map (.map id (·.held))))
           weights := x.weights.map (.map id (.map (·.held) (·.held))), numbers := x.numbers.map (.map (·.held) id)
           cells := x.cells.map (.map (·.held) (.map (·.held) id)) }
def Carried.V.held (y : Carried.V) : Readable.Carried.V := { y with a := y.a.map (·.held) id, b := y.b.map (·.held) id }
def Carried.V.of (y : Readable.Carried.V) : Carried.V := { y with a := y.a.map .of id, b := y.b.map .of id }
def LateClaim.V.out (x : LateClaim.V) : Readable.LateClaim.V := { x with toLateSum := x.toLateSum.out, carried := x.carried.map (·.held), left := x.left.map (·.held) }
/-- A claim without terms. -/
def LateClaim.V.start (q : Direct.LeafV) (next : Number) (named : List Dy.Atom.V) (returned : List Readable.Carried.V)
    (returns : List Number := []) (held : List ℕ := []) : LateClaim.V :=
  ⟨⟨.of q, .of q, next.sheet, [], [], [], returned.map (·.number) ++ returns, [], held, 0⟩, named, returned.map .of, next, []⟩
theorem den_out {a : LateClaim} {b} (h : den ω a b) : Direct.den ω a b.out := by
  have map {α β γ} [Sem α β] [Direct.Sem α γ] {l : List α} {m} {f : β → γ} (h : den ω l m) (g : ∀ a b, den ω a b → Direct.den ω a (f b)) :
      Direct.den ω l (m.map f) := List.forall₂_map_right_iff.2 (h.imp g)
  obtain ⟨⟨q, phi, sheet, T, W, N, r, C, u, v⟩, n, k, e, l⟩ := h
  exact ⟨⟨q.1, phi.1, sheet, map T fun _ _ h => ⟨h.1.1, map h.2 fun _ _ h => ⟨h.1, h.2.1⟩⟩, map W fun _ _ h => ⟨h.1, h.2.1.1, h.2.2.1⟩,
    map N fun _ _ h => ⟨h.1.1, h.2⟩, r, map C fun _ _ h => ⟨h.1.1, h.2.1.1, h.2.2⟩, u, v⟩, n,
    map k fun _ _ h => ⟨h.1, ⟨h.2.1.1.1, h.2.1.2⟩, ⟨h.2.2.1.1.1, h.2.2.1.2⟩, h.2.2.2⟩, e, map l fun _ _ h => h.1⟩
end Readable.Direct.Mod
