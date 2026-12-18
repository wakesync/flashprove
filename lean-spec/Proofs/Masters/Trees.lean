-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalStarRoomsServe
/-! The implementation's nodes, stocks and bonds with the page's table of salts, for 2^26 trees, and its error with one more
hash query for each turn, which the page's receipts need. The proofs are the implementation's. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p]
namespace Ridden
variable {Secrets Both : Type} (D : Ridden p Secrets Both)
def stockBy (blank : Secrets) : Star.Stock := { D.stock blank with trees := 2 ^ 26 }
def bondBy (some : Secrets × Both) : Star.Bond := { D.bond some with trees := 2 ^ 26 }
variable {D} {Shared : Secrets → List Bytes → Both → ℕ × Iop.Size × (ℕ → Bytes) → Bytes → Prop} {certs tails ε moves asks}
variable (f : D.Each Shared certs tails ε moves asks)
include f
theorem madeBy (blank x h) : ∀ b ∈ (((D.stockBy blank).make x).run h).support, Shows b.2.2 (D.name, ⟨(D.A.codeAt true).n, 16 * D.A.rows⟩, D.word x b.1) ∧ D.A.CpIndex (D.root x) (D.A.tailOf D.plans b.1 1) b.2.2.data.1 := fun b m => by
  obtain ⟨_, f⟩ := f x
  obtain ⟨d, u, v⟩ := mem_bind m; obtain ⟨a, w, rfl⟩ := mem_map_run v
  rw [Ride.run_step, PMF.mem_support_pure_iff] at w
  simp only [w, Star.Stock.release, evaluate_bind, evaluate_pure]
  exact System.shows f.side.1 f.side.2.1 f.side.2.2.1 (f.side.2.2.2.1 ()) _ _ h _ (salts_full (x := D.rider.draw) (fun _ => trivial) u) ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩
def stockGoodBy (big : D.B.forest ≤ 2 ^ 26) (blank) : (D.stockBy blank).Good (D.plans.opens * D.plans.serves) ε ⟨2 * moves + 1, 4 * moves + 2, moves, 1, asks, 0⟩ :=
  let k := stockGood f blank
  ⟨k.draw, k.plain, ⟨k.table.1.trans big, k.table.2⟩, fun y d c => (k.small y d c).imp_right (·.imp_right (·.imp_right (·.imp_right
    (·.imp fun _ u => ⟨⟨u.1.1.trans big, u.1.2⟩, u.2⟩)))), k.even, k.asks, k.offline, k.hides, k.salted, k.drops⟩
def bondGoodBy (big : D.B.forest ≤ 2 ^ 26) (some) {guess} (small : D.B.guess D.H ≤ guess) (light : D.B.toils false 32) : (D.bondBy some).Good guess moves asks :=
  let k := bondGood f some small light
  ⟨⟨k.copies.1, k.copies.2.1, k.copies.2.2.1.trans big, k.copies.2.2.2⟩, k.label, k.neat.imp fun _ u => ⟨⟨u.1.1.trans big, u.1.2⟩, u.2⟩,
    k.within, fun τ s side z t kept move m => by have := k.opened τ s side z t kept move m; cases move <;> exact this, k.online, k.hides⟩
end Ridden
end KL
