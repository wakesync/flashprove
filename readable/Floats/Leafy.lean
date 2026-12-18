-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What late claims may read, and ledgers that differ only in late messages. -/
import Floats.Carried
import Floats.IdentityHonest
import Direct.HonestStageKit
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
variable {L L' : Ledger} {α β : Type} {f : Hid → α}
namespace Ledger
/-- Along the path, the value reads only the witness. -/
def Leafy (L : Ledger) (f : Hid → α) : Prop := ∀ h h', L.path h → L.path h' → h.leaves = h'.leaves → f h = f h'
theorem Leafy.mono (a : L.Leafy f) (le : L ≤ L') : L'.Leafy f := fun h h' p q => a h h' (le.path p) (le.path q)
theorem Leafy.plainly (a : L.Leafy f) : L.Plainly f := fun h h' s => a h h' s.left s.right s.leaves
theorem Leafy.settled (a : L.Leafy f) : L.Settled f := fun h h' s => a h h' s.left s.right s.leaves
def SpentUnder (L : Ledger) (n : ℕ) : Prop := ∀ k, L.own.spent k → k < 2 ^ 18 * n
theorem SpentUnder.mono {n n'} (a : L.SpentUnder n) (own : L'.own = L.own) (le : n ≤ n') : L'.SpentUnder n' :=
  fun k m => (a k (own ▸ m)).trans_le (Nat.mul_le_mul_left _ le)
variable [Setting]
/-- The number is written, short and right. -/
def Carrying (L : Ledger) (Θ : Hid → Tabs Dya) (y : Carried.V) : Prop := ∃ v : Hid → List ℕ → ℤ, L.Leafy v ∧
  L.Has (Number.words.V y.number cardCount) (v · ·) ∧ ∀ h, L.path h → (∀ l, -2 ^ 72 ≤ v h l ∧ v h l < 2 ^ 72) ∧ y.Right (Θ h)
      fun _ => v h
theorem Carrying.wrote {Θ y} (a : L.Carrying Θ y) : L.Wrote y.number := let ⟨_, a, b, d⟩ := a
  ⟨_, a.settled.map fun u l => (u l : F), b, fun h p _ _ _ _ => ⟨_, ((d h p).1 _).1, ((d h p).1 _).2, rfl⟩⟩
end Ledger
/-- The values are bf16 numbers. -/
def Dy.Atom.V.Short [Setting] (a : Dy.Atom.V) (Θ : Tabs Dya) : Prop :=
  ∀ η, InRange η → ∃ n : ℤ, |n| ≤ 2 ^ (128 + 133) ∧ a.val Θ (a.axes.map η) * 2 ^ 133 = n
end Readable.Direct
