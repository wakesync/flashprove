-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Actions that only define arrays. -/
import Prover.Modular.Polynomials
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod.Sumcheck
open KL
variable [Setting] [Judge] {α β : Type} {m : V β} {p q : β → Prop} {l : List α}
/-- An action that only defines arrays. -/
def Gives (m : V β) (p : β → Prop) : Prop := ∀ s, wp m s fun b s' => s' = s ∧ p b
theorem Gives.mono (h : Gives m p) (g : ∀ b, p b → q b) : Gives m q := fun s => wp_mono (h s) fun b _ => .imp_right (g b)
theorem Gives.wp (h : Gives m p) {s Q} (g : ∀ b, p b → Q b s) : wp m s Q := wp_mono (h s) fun b _ ⟨e, a⟩ => e ▸ g b a
theorem gives_pure {b : β} (h : p b) : Gives (pure b) p := fun _ => wp_pure ⟨rfl, h⟩
theorem Gives.bind {f : β → V α} {r} (h : Gives m p) (g : ∀ b, p b → Gives (f b) r) : Gives (m >>= f) r :=
  fun s => wp_bind (h.wp fun b a => g b a s)
theorem Gives.bind_eq {f : β → V α} {r v} (h : Gives m (· = v)) (g : Gives (f v) r) : Gives (m >>= f) r := h.bind fun _ e => e ▸ g
theorem gives_ite {c} [Decidable c] {m' : V β} (h : c → Gives m p) (g : ¬c → Gives m' p) : Gives (if c then m else m') p := by
  split; exacts [h ‹_›, g ‹_›]
theorem gives_define {a : ArrV} : Gives (V.define a) (·.toArrV = a.held) := gives_pure rfl
theorem held_one {n i : ℕ} (f : ℕ → F) (h : i < n) : (ArrV.mk [n] (onFirst fun i => onNone (f i))).held [i] = f i :=
  if_pos (.cons (Nat.le_pred_of_lt h) .nil)
theorem held_two {n i k j : ℕ} (f : ℕ → ℕ → F) (h : i < n) (g : j < k) :
    (ArrV.mk [n, k] (onFirst fun i => onFirst fun j => onNone (f i j))).held [i, j] = f i j :=
  if_pos (.cons (Nat.le_pred_of_lt h) (.cons (Nat.le_pred_of_lt g) .nil))
theorem held_none (c : F) : (ArrV.mk [] (onNone c)).held [] = c := rfl
theorem gives_constants (xs : List ℤ) : Gives (constants.V xs) (·.toArrV = constantsF xs) := gives_define
theorem constantsF_at (xs : List ℤ) {i} (h : i < xs.length) : constantsF xs [i] = xs[i] := by
  refine (held_one _ h).trans ?_
  rw [List.mapIdx_eq_ofFn, List.sum_ofFn, Finset.sum_eq_single ⟨i, by simpa using h⟩] <;> simp +contextual [Fin.ext_iff, eq_comm]
theorem gives_mapM {f : α → V β} {r : α → β → Prop} (h : ∀ a ∈ l, Gives (f a) (r a)) : Gives (l.mapM f) (List.Forall₂ r l) := by
  induction l with
  | nil => exact gives_pure .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind fun _ x => (ih fun a m => h a (.tail _ m)).bind fun _ y => gives_pure (.cons x y)
theorem gives_mapM_eq {f : α → V β} {g : α → β} (h : ∀ a ∈ l, Gives (f a) (· = g a)) : Gives (l.mapM f) (· = l.map g) :=
  (gives_mapM h).mono fun _ e => by clear h; induction e <;> simp_all
theorem gives_flatMapM {f : α → V (List β)} {g : α → List β} (h : ∀ a ∈ l, Gives (f a) (· = g a)) : Gives (l.flatMapM f) (· = l.flatMap g) := by
  induction l with
  | nil => exact gives_pure rfl
  | cons a l ih => rw [List.flatMapM_cons]; exact (h a (.head _)).bind_eq ((ih fun a m => h a (.tail _ m)).bind_eq (gives_pure rfl))
theorem gives_forIn {f : α → β → V (ForInStep β)} {g : β → α → β} (h : ∀ a ∈ l, ∀ b, Gives (f a b) (· = .yield (g b a))) (b) :
    Gives (forIn l b f) (· = l.foldl g b) := by
  induction l generalizing b with
  | nil => exact gives_pure rfl
  | cons a l ih => rw [List.forIn_cons]; exact (h a (.head _) b).bind_eq (ih (fun a m => h a (.tail _ m)) _)
end Readable.Direct.Mod.Sumcheck
