-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for comparisons, sorting, tags and tables. -/
import Modular.Twins.Table
import Protocol.Tensor
noncomputable section
open scoped Classical
namespace Readable.Direct.Mod
variable [Setting] {ω : World} {α β α' β' : Type} [Sem α β] [Sem α' β'] {l l₁ : List α} {m m₁ : List β} {a a₁ : α} {b b₁ : β}
def maskValue (x : Stride) (i : ℕ) : F := (Direct.maskValue x i).valMinAbs
@[denM] theorem den_maskEntry {n} : den ω (maskEntry n) (maskValue n) := fun _ _ _ _ h =>
  reads_mask (.cons (Direct.den_ixAdd Direct.den_num (Direct.den_ixMul h)) (.cons Direct.den_num .nil))

/-- Comparisons mean comparisons. -/
class Compares (α : Type) {β : outParam Type} [Sem α β] [BEq α] [outParam (BEq β)] : Prop where
  den : ∀ {ω} {a a₁ : α} {b b₁}, den ω a b → den ω a₁ b₁ → (a == a₁) = (b == b₁)
instance {α} [Sem α α] [Same α] [BEq α] : Compares α := ⟨fun h g => by rw [den_eq h, den_eq g]⟩
instance : BEq TagV := ⟨fun s t => s.Same t⟩
instance : Compares Tag := ⟨den_tagEq⟩
section
variable [BEq α] [BEq β] [Compares α]
instance [BEq α'] [BEq β'] [Compares α'] : Compares (α × α') := ⟨fun h g => congrArg₂ and (Compares.den h.1 g.1) (Compares.den h.2 g.2)⟩
instance : Compares (List α) := ⟨fun {_ _ l _ m} h g => by
  induction h generalizing l m with
  | nil => cases g <;> rfl
  | cons e _ ih => cases g; exacts [rfl, congrArg₂ and (Compares.den e ‹_›) (ih ‹_›)]⟩
@[denM] theorem den_beq : den ω a b → den ω a₁ b₁ → den ω (a == a₁) (b == b₁) := Compares.den
@[denM] theorem den_bne : den ω a b → den ω a₁ b₁ → den ω (a != a₁) (b != b₁) := fun h g => congrArg _ (Compares.den h g)
@[denM] theorem den_erase : den ω l m → den ω a b → den ω (l.erase a) (m.erase b) := fun h g => by
  induction h with
  | nil => exact .nil
  | cons e t ih => simp only [List.erase_cons, Compares.den e g]; exact den_ite t (.cons e ih)
@[denM] theorem den_eraseDups : den ω l m → den ω l.eraseDups m.eraseDups := fun h => by
  suffices ∀ {l₁ m₁}, den ω l₁ m₁ → den ω (List.eraseDupsBy.loop (· == ·) l l₁) (List.eraseDupsBy.loop (· == ·) m m₁) from this .nil
  induction h with
  | nil => exact den_reverse
  | cons e _ ih =>
    intro _ _ g; simp only [List.eraseDupsBy.loop, den_eq (den_any g fun _ le _ _ k => den_beq (Sem.mono le e) k)]
    split; exacts [ih g, ih (.cons e g)]
@[denM] theorem den_isPerm : den ω l m → den ω l₁ m₁ → den ω (l.isPerm l₁) (m.isPerm m₁) := fun h g => by
  induction h generalizing l₁ m₁ with
  | nil => exact den_isEmpty g
  | cons e _ ih =>
    refine congrArg₂ and ?_ (ih (den_erase g e))
    rw [List.contains_eq_any_beq, List.contains_eq_any_beq]; exact den_any g fun _ le _ _ k => den_beq (Sem.mono le e) k
@[denM] theorem den_count : den ω a b → den ω l m → den ω (l.count a) (m.count b) := fun e => den_countP fun _ le _ _ k => den_beq k (Sem.mono le e)
end
@[denM] theorem den_tails : den ω l m → den ω l.tails m.tails := fun h => by
  induction h with
  | nil => exact .cons .nil .nil
  | cons e t ih => exact .cons (.cons e t) ih
end Readable.Direct.Mod
