-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Further rules for lists and comparisons. -/
import Gauge.Advice.Steps
set_option linter.unusedSectionVars false
namespace Readable.Advised
section
variable [Setting] {ω : World} {α β α' β' : Type} [Sem α β] [Sem α' β'] {l l₁ : List α} {m m₁ : List β} {a a₁ : α} {b b₁ : β}

/-- Comparisons mean comparisons. -/
class Compares (α : Type) {β : outParam Type} [Sem α β] [BEq α] [outParam (BEq β)] : Prop where
  den : ∀ {ω} {a a₁ : α} {b b₁}, den ω a b → den ω a₁ b₁ → (a == a₁) = (b == b₁)
instance {α} [Sem α α] [Same α] [BEq α] : Compares α := ⟨fun h g => by rw [den_eq h, den_eq g]⟩
section
variable [BEq α] [BEq β] [Compares α]
instance [BEq α'] [BEq β'] [Compares α'] : Compares (α × α') := ⟨fun h g => congrArg₂ and (Compares.den h.1 g.1) (Compares.den h.2 g.2)⟩
instance : Compares (List α) := ⟨fun {_ _ l _ m} h g => by
  induction h generalizing l m with
  | nil => cases g <;> rfl
  | cons e _ ih => cases g; exacts [rfl, congrArg₂ and (Compares.den e ‹_›) (ih ‹_›)]⟩
@[denA] theorem den_beq : den ω a b → den ω a₁ b₁ → den ω (a == a₁) (b == b₁) := Compares.den
@[denA] theorem den_bne : den ω a b → den ω a₁ b₁ → den ω (a != a₁) (b != b₁) := fun h g => congrArg _ (Compares.den h g)
@[denA] theorem den_erase : den ω l m → den ω a b → den ω (l.erase a) (m.erase b) := fun h g => by
  induction h with
  | nil => exact .nil
  | cons e t ih => simp only [List.erase_cons, Compares.den e g]; exact den_ite t (.cons e ih)
@[denA] theorem den_eraseDups : den ω l m → den ω l.eraseDups m.eraseDups := fun h => by
  suffices ∀ {l₁ m₁}, den ω l₁ m₁ → den ω (List.eraseDupsBy.loop (· == ·) l l₁) (List.eraseDupsBy.loop (· == ·) m m₁) from this .nil
  induction h with
  | nil => exact den_reverse
  | cons e _ ih =>
    intro _ _ g; simp only [List.eraseDupsBy.loop, den_eq (den_any g fun _ le _ _ k => den_beq (Sem.mono le e) k)]
    split; exacts [ih g, ih (.cons e g)]
@[denA] theorem den_isPerm : den ω l m → den ω l₁ m₁ → den ω (l.isPerm l₁) (m.isPerm m₁) := fun h g => by
  induction h generalizing l₁ m₁ with
  | nil => exact den_isEmpty g
  | cons e _ ih =>
    refine congrArg₂ and ?_ (ih (den_erase g e))
    rw [List.contains_eq_any_beq, List.contains_eq_any_beq]; exact den_any g fun _ le _ _ k => den_beq (Sem.mono le e) k
@[denA] theorem den_count : den ω a b → den ω l m → den ω (l.count a) (m.count b) := fun e => den_countP fun _ le _ _ k => den_beq k (Sem.mono le e)
end
@[denA] theorem den_tails : den ω l m → den ω l.tails m.tails := fun h => by
  induction h with
  | nil => exact .cons .nil .nil
  | cons e t ih => exact .cons (.cons e t) ih
end
@[denA] theorem den_zipWithAll [Setting] {α β γ δ} [Sem α β] [Sem γ δ] {ω} {f : Option α → Option α → γ} {g l m l' m'} (h : den ω f g)
    (a : den ω l m) (b : den ω l' m') : den ω (List.zipWithAll f l l') (List.zipWithAll g m m') := by
  induction a generalizing l' m' with
  | nil => simp only [List.nil_zipWithAll]; induction b with
    | nil => exact .nil
    | cons y _ ih => exact .cons (den_app (den_app h .none) (.some y)) ih
  | cons x _ ih => cases b with
    | nil => have := ih .nil; simp only [List.zipWithAll_nil] at this ⊢; exact .cons (den_app (den_app h (.some x)) .none) this
    | cons y b => exact .cons (den_app (den_app h (.some x)) (.some y)) (ih b)
@[denA] theorem den_mapIdxM [Setting] {α β γ δ M N} [Sem α β] [Sem γ δ] [Monad M] [Monad N] [MonadSem M N] {ω} {f : ℕ → α → M γ} {g l m}
    (h : den ω f g) (a : den ω l m) : den ω (List.mapIdxM f l) (List.mapIdxM g m) := by
  suffices ∀ ω', ω ≤ ω' → ∀ x y, den ω' x y → den ω' (List.mapIdxM.go f l x) (List.mapIdxM.go g m y) from this _ le_rfl _ _ .nil
  induction a with
  | nil => exact fun _ _ _ _ d => MonadSem.pure d
  | cons e _ ih => exact fun _ le _ _ d => MonadSem.bind (h _ le _ _ (den_size d) _ le_rfl _ _ (Sem.mono le e))
                     fun _ le' _ _ z => ih _ (le.trans le') _ _ (den_push (Sem.mono le' d) z)
@[denA] theorem den_modifyLast [Setting] {α β} [Sem α β] {ω} {f : α → α} {g l m} (h : den ω f g) (a : den ω l m) :
    den ω (List.modifyLast f l) (List.modifyLast g m) := by
  suffices ∀ x y, den ω x y → den ω (List.modifyLast.go f l x) (List.modifyLast.go g m y) from this _ _ .nil
  induction a with
  | nil => exact fun _ _ _ => .nil
  | cons e a ih => cases a with
    | nil => exact fun _ _ d => by simp only [List.modifyLast.go, Array.toListAppend_eq]; exact den_append d (.cons (den_app h e) .nil)
    | cons => exact fun _ _ d => ih _ _ (den_push d e)
@[denA] theorem den_orElse [Setting] {α β} [Sem α β] {ω} {a : Option α} {b f g} (h : den ω a b) (k : den ω f g) :
    den ω (a.orElse f) (b.orElse g) := by cases h; exacts [.some ‹_›, k _ le_rfl () () rfl]
@[denA] theorem den_modifyHead [Setting] {ω α β} [Sem α β] {f : α → α} {g} {l : List α} {m} (h : den ω f g) (u : den ω l m) :
    den ω (l.modifyHead f) (List.modifyHead g m) := by cases u; exacts [.nil, .cons (den_app h ‹_› :) ‹_›]
@[denA] theorem den_wayIs [Setting] {ω α β} [Sem α β] {a n : ℕ} {x y : α} {u v : β} (h : den ω x u) (g : den ω y v) :
    den ω (dite (a = n) (Eq.ndrec_symm (motive := fun _ => α) x) fun _ => y) (if a = n then u else v) := by
  split
  · subst a; exact h
  · exact g
section
variable [Setting] {ω : World} {α β α' β' γ δ : Type} [Sem α β] [Sem α' β'] [Sem γ δ]
instance semSum : Sem (α ⊕ α') (β ⊕ β') := ⟨fun ω => Sum.LiftRel (den ω) (den ω), fun le => .mono (fun _ _ => Sem.mono le) fun _ _ => Sem.mono le⟩
@[denA] theorem den_inl {a : α} {b} : den ω a b → den ω (.inl a : α ⊕ α') (.inl b) := .inl
@[denA] theorem den_inr {a : α'} {b} : den ω a b → den ω (.inr a : α ⊕ α') (.inr b) := .inr
@[denA] theorem den_sumCases {x : α ⊕ α'} {y} {f : α → γ} {g f' g'} : den ω x y → den ω f f' → den ω g g' →
    den ω (Sum.casesOn (motive := fun _ => γ) x f g) (y.elim f' g') := fun h a b => by cases h; exacts [(den_app a ‹_› :), (den_app b ‹_› :)]
end
variable [Setting] {ω : World} {α β α' β' : Type} [Sem α β] [Sem α' β']
@[denA] theorem den_foldrM {M N} [Monad M] [Monad N] [LawfulMonad M] [LawfulMonad N] [MonadSem M N] {f : α → α' → M α'} {g a b} {l : List α} {m : List β} (h : den ω f g) (u : den ω a b) (v : den ω l m) :
    den ω (l.foldrM f a) (m.foldrM g b) := by unfold List.foldrM; twinA
end Readable.Advised
