-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twinD of the page on relations. -/
import Dyadic.Tensor
import Protocol.Relation
noncomputable section
namespace Readable.Direct.Dy
open Readable.Model Model
instance : Plain Shape := {}
twin_structureD Closing Relation
@[denD] theorem den_zipWithAll [Setting] {α β γ δ} [Sem α β] [Sem γ δ] {ω} {f : Option α → Option α → γ} {g l m l' m'} (h : den ω f g)
    (a : den ω l m) (b : den ω l' m') : den ω (List.zipWithAll f l l') (List.zipWithAll g m m') := by
  induction a generalizing l' m' with
  | nil => simp only [List.nil_zipWithAll]; induction b with
    | nil => exact .nil
    | cons y _ ih => exact .cons (den_app (den_app h .none) (.some y)) ih
  | cons x _ ih => cases b with
    | nil => have := ih .nil; simp only [List.zipWithAll_nil] at this ⊢; exact .cons (den_app (den_app h (.some x)) .none) this
    | cons y b => exact .cons (den_app (den_app h (.some x)) (.some y)) (ih b)
@[denD] theorem den_mapIdxM [Setting] {α β γ δ M N} [Sem α β] [Sem γ δ] [Monad M] [Monad N] [MonadSem M N] {ω} {f : ℕ → α → M γ} {g l m}
    (h : den ω f g) (a : den ω l m) : den ω (List.mapIdxM f l) (List.mapIdxM g m) := by
  suffices ∀ ω', ω ≤ ω' → ∀ x y, den ω' x y → den ω' (List.mapIdxM.go f l x) (List.mapIdxM.go g m y) from this _ le_rfl _ _ .nil
  induction a with
  | nil => exact fun _ _ _ _ d => MonadSem.pure d
  | cons e _ ih => exact fun _ le _ _ d => MonadSem.bind (h _ le _ _ (den_size d) _ le_rfl _ _ (Sem.mono le e))
                     fun _ le' _ _ z => ih _ (le.trans le') _ _ (den_push (Sem.mono le' d) z)
@[denD] theorem den_modifyLast [Setting] {α β} [Sem α β] {ω} {f : α → α} {g l m} (h : den ω f g) (a : den ω l m) :
    den ω (List.modifyLast f l) (List.modifyLast g m) := by
  suffices ∀ x y, den ω x y → den ω (List.modifyLast.go f l x) (List.modifyLast.go g m y) from this _ _ .nil
  induction a with
  | nil => exact fun _ _ _ => .nil
  | cons e a ih => cases a with
    | nil => exact fun _ _ d => by simp only [List.modifyLast.go, Array.toListAppend_eq]; exact den_append d (.cons (den_app h e) .nil)
    | cons => exact fun _ _ d => ih _ _ (den_push d e)
instance [Setting] : Append Closing.V := ⟨fun a b => ⟨a.tables ++ b.tables, a.weights ++ b.weights⟩⟩
@[denD] theorem den_closings [Setting] {ω} {a b : Closing} {x y} (h : den ω a x) (g : den ω b y) : den ω (a ++ b) (x ++ y) := by
  show den _ (Closing.mk ..) (Closing.V.mk ..); twinD
twinD beside added Tensor.bits Tensor.from weighed marking counting declare weight store table hashLast takeUnhashed Grid.frame Grid.change
twinD Grid.zeroProducts Grid.zeroProduct Grid.bit Grid.covered Grid.rule Grid.whole Grid.varying rule spend take
end Readable.Direct.Dy
