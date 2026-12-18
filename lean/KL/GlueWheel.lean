-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueWheel.lean: services, roots and bonds in one view, at any tables. The proof follows KL/FinalStarRooms. -/
import KL.GlueBound
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
/-- What is public of services under common roots. -/
structure Wheel where
  (n m k : ℕ)
  setup : Fin n → Setup
  base : Fin n → Scrolls
  Mode : Fin n → Type
  budget : Fin n → LinkBudget
  nodeOf : Fin k → Fin n
  rootOf : Fin k → Fin m
  guard : Fin k → Bool
  bound : ∀ e, Bound (setup (nodeOf e)) (base (nodeOf e)) (guard e)
  maker : Fin m → Fin k
namespace Wheel
variable (J : Wheel) {X X' : Fin J.n → Type} {Z Z' : Fin J.k → Type}
abbrev planned (i) := (J.base i).plans (J.setup i).schedules.pair
abbrev Drawn (i) := (J.setup i).kernel.Both (J.planned i)
variable (P : ∀ i, Star.Parts (J.Mode i) (X i) (J.Drawn i × Salts) ℕ) (D : ∀ e, Ridden p128 (Z e) (J.Drawn (J.nodeOf e))) (some : ∀ e, Z e)
abbrev star : Compiler.Star ℕ := ⟨J.n, J.m, J.k, fun i => (P i).node (J.budget i), fun j => (D (J.maker j)).stock (some _), fun e => (D e).bond (some e, fun _ _ => 0, fun _ _ => 0), J.nodeOf, J.rootOf⟩
variable (x : ∀ i, X i) (z : ∀ e, Z e)
abbrev hands : (J.star P D some).Secrets := ⟨x, fun j => z (J.maker j), fun e r d => (z e, r.1, Tied.retape [(J.bound e).told.1.tail - 1, (J.bound e).told.1.rows - 1] d)⟩
abbrev interface : Interface := ((Ride.Linked Unit ℕ).all fun i => Option (J.Mode i)).also ((Fin J.m → Star.Posted) × (Fin J.k → List Bytes))
def service : Service J.interface := (J.star P D some).service (J.hands P D some x z)
def program : Star.Program J.interface (Option (List Bool × List ℕ)) (Option (List ℕ)) := Star.program ((J.star P D some).standing (J.hands P D some x z))
omit x z
omit D some
/-- The bonds of a root have its rows, and each reads the copy that its service shows. -/
def Fit (x : ∀ i, X i) (z : ∀ e, (J.bound e).Hands) : Prop := ∀ e, (z e).2.rows = (z (J.maker (J.rootOf e))).2.rows ∧ let A := (P (J.nodeOf e)).node (J.budget (J.nodeOf e))
  ∀ h, ∀ r ∈ (lawOf A.honest.sample).support, let a := (A.sides (x _) r).evaluate h; ∀ c, ∃ w, (J.setup _).kernel.Shares (J.planned _) (z e).1.1 c (z e).1.2 a.1 r.1 w (a.2 c).data.1 ∧ Shows (a.2 c) w
end Wheel
end KL.Final
