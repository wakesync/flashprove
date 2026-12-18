-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GluePair.lean: twins and bonds at two rules for their tables. -/
import KL.GlueRing
noncomputable section
namespace KL
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace Final.Joined
variable {setup setup' : Setup} {P : Footing setup} {P' : Footing setup'} {g g' : Bool} (t : Joined P g)
/-- The same twin or bond beside other tables, under another rule for the root's rows. -/
abbrev moved (W meets) (rule : t.Rule) : Joined ⟨P.plans, W, meets, P.passes⟩ g := { t.under rule with }
abbrev fixed {R x y} (k : t.Matches x y) (f : R → setup.kernel.Both P.planned) : Ridden p128 Unit R := (t.free.only (t.secret k)).via f
abbrev cut := [t.told.1.tail - 1, t.told.1.rows - 1]
theorem pair {R W meets rule x y x' y'} (k : t.Matches x y) (k' : (t.moved W meets rule).Matches x' y') (f : R → _) : ∃ D : Ridden p128 Bool R, ∀ b, D.only b = bif b then (t.moved W meets rule).fixed k' f else t.fixed k f := by
  cases g <;> exact let A := (t.moved W meets rule).fixed k' f; let B := t.fixed k f
    ⟨{ B with once b := bif b then A.once () else B.once (), root b := bif b then A.root () else B.root (), W b := bif b then A.W () else B.W (), mix b := bif b then A.mix () else B.mix () }, fun | true | false => rfl⟩
theorem strap {R R'} (t' : Joined P' g') (same : t.told = t'.told) {x x' y y'} (k : t.Matches x y) (k' : t'.Matches x' y') (e : y = y') (f : R → _) (f' : R' → _) {Shared}
    (le : ∀ s r w v, Shared s r w v → setup.kernel.Shares P.planned P.tables g x s (f r) w v) : Strap (t.fixed k f) (t'.fixed k' f') t.cut Shared t.both.certs t.both.tails := by
  subst e
  exact ⟨(each t (t.secret k)).imp fun _ u => u.via f fun _ => le, fun d _ => carried t t' same k k' d⟩
end Final.Joined
end KL
