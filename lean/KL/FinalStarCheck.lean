-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStarCheck.lean: a yes of klo circle gives what hiding under common roots asks of texts and counts. -/
import KL.BondMain
import KL.FinalStarRooms
namespace KL.Final
open KL.Klv KL.Bond FlashProve
variable {n m k : ℕ} (memberOf : Fin k → Fin n) (rootOf : Fin k → Fin m) (guard : Fin k → Bool) (maker : Fin m → Fin k) (makes : ∀ j, rootOf (maker j) = j) (pin : Fin n → List UInt8) (plan : Fin k → List UInt8) {rooms : List Seat}
/-- **Setups**: on the lines of these setups and bonds, within the printed limits. Any bond on a root may make it. -/
theorem checkedJoint {setup : Fin n → Setup} (provider : ∀ i, Provider (setup i)) (budget : Fin n → VerifiableInference.LinkBudget) (tie : ∀ e, Tied (provider (memberOf e)) (guard e)) :
    let seat i := seatOf (pin i) (setup i).schedules (provider i).plans; let bonds : List Placed := List.ofFn fun e => (memberOf e, rootOf e, strapOf (plan e) (guard e) (setup (memberOf e)).schedules (tie e).root (tie e).both)
    circle (List.ofFn seat) rooms bonds → (∀ i, (budget i).batches ≤ batchesOf bonds i (seat i)) → ∃ same, Joint.HasRoom ⟨n, m, k, setup, provider, budget, memberOf, rootOf, guard, tie, maker, makes, same⟩ := fun yes few =>
  have ⟨a, b, c⟩ := circle_gives yes
  ⟨fun e => (c e).2.2 _ (makes _), a, fun e i => (c e).1 _ (.inl ⟨i, rfl⟩), fun i => b i _ (few i), fun j => by have := (c (maker j)).2.1; rw [makes] at this; exact this⟩
/-- The line of each further room is among those that were checked. -/
def Member.Lined (rooms : List Seat) : Member → Prop | .setup .. => True | .rooms r .. => ∀ room ≠ 0, ∃ x ∈ rooms, x.describe = (r.files room).schedules.describe
/-- **Setups and rooms**: a kit's line is that of room 0. -/
theorem checkedCircle (member : Fin n → Member) (tables : ∀ i, (member i).Tables) (tie : ∀ e, Joined ((member (memberOf e)).footing (tables _)) (guard e)) (lined : ∀ i, (member i).Lined rooms) :
    let seat i := seatOf (pin i) (member i).base.schedules (member i).plans; let bonds : List Placed := List.ofFn fun e => (memberOf e, rootOf e, strapOf (plan e) (guard e) (member (memberOf e)).base.schedules (tie e).root (tie e).both)
    circle (List.ofFn seat) rooms bonds → (∀ i, (member i).budget.batches ≤ batchesOf bonds i (seat i)) → ∃ same, Circle.HasRoom ⟨n, m, k, member, tables, memberOf, rootOf, guard, tie, maker, makes, same⟩ := fun yes few => by
  have ⟨a, b, c⟩ := circle_gives yes
  refine ⟨fun e => (c e).2.2 _ (makes _), a, fun e i => ?_, fun i => b i _ (few i), fun j => by have := (c (maker j)).2.1; rw [makes] at this; exact this⟩
  have u : Unrelated (tie e).root.papers.describe (member i).base.schedules.describe := (c e).1 _ (.inl ⟨i, rfl⟩)
  have v x (y : x ∈ rooms) : Unrelated (tie e).root.papers.describe x.describe := (c e).1 _ (.inr y)
  have w := lined i
  dsimp only; generalize (tie e).root.papers.describe = d at *; generalize member i = M at u w ⊢
  cases M; · exact u
  exact fun room => (eq_or_ne room 0).elim (· ▸ u) fun ne => let ⟨x, y, z⟩ := w room ne; z ▸ v x y
end KL.Final
