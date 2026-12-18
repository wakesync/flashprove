-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Masks that are runs of ones, and the indices that they leave alive. -/
import Direct.Twins.Words
import Direct.TensorSums
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open Direct List
local notation "𝔽" => Direct.F
def ind (p : Prop) : 𝔽 := if p then 1 else 0
section
variable {p q : Prop}
theorem ind_pos (h : p) : ind p = 1 := if_pos h
theorem ind_neg (h : ¬p) : ind p = 0 := if_neg h
@[simp] theorem ind_true : ind True = 1 := ind_pos trivial
@[simp] theorem ind_false : ind False = 0 := ind_neg id
theorem ind_and : ind (p ∧ q) = ind p * ind q := by by_cases p <;> by_cases q <;> simp [*]
@[simp] theorem ind_mul_self : ind p * ind p = ind p := by rw [← ind_and, and_self]
theorem ind_eq_one : ind p = 1 ↔ p := by by_cases p <;> simp [*]
theorem ind_mul {x : 𝔽} (h : ¬p → x = 0) : ind p * x = x := by by_cases c : p <;> simp [*]
theorem ind_congr {x : 𝔽} (h : x ≠ 0 → (p ↔ q)) : ind p * x = ind q * x := by by_cases c : x = 0 <;> simp [*]
theorem prod_ind {α} (l : List α) (p : α → Prop) : (l.map fun x => ind (p x)).prod = ind (∀ x ∈ l, p x) := by
  induction l <;> simp [ind_and, *]
end
/-- The axes with several entries. -/
def many (A : Axes) : Axes := A.filter (1 < ·.size)
def Unmasked (A : Axes) : Prop := ∀ v ∈ A, v.masks = []
theorem unmask {v : Axis} (h : v.masks = []) : { v with masks := [] } = v := by cases v; cases h; rfl
variable {A B : Axes} {ms : List (List Mask)}
theorem Unmasked.bare (h : Unmasked A) : Readable.bare A = A := (map_congr_left fun v m => unmask (h v m)).trans (map_id' _)
theorem unmasked_bare : Unmasked (bare A) := forall_mem_map.2 fun _ _ => rfl
@[simp] theorem bare_bare : bare (bare A) = bare A := unmasked_bare.bare
@[simp] theorem sizes_bare : sizes (bare A) = sizes A := map_map
@[simp] theorem volume_bare : volume (bare A) = volume A := congrArg prod sizes_bare
@[simp] theorem length_bare : (bare A).length = A.length := length_map _
theorem bare_append : bare (A ++ B) = bare A ++ bare B := map_append
@[simp] theorem bare_masked : bare (masked A ms) = bare A := ext_getElem (by simp [masked]) (by simp [bare, masked])
@[simp] theorem sizes_masked : sizes (masked A ms) = sizes A := by rw [← sizes_bare, bare_masked, sizes_bare]
@[simp] theorem masked_bare : masked (bare A) (A.map (·.masks)) = A := ext_getElem (by simp [masked]) (by simp +contextual [bare, masked])
theorem masked_cons {a} : masked (a :: A) ms = { a with masks := ms.headD [] } :: masked A ms.tail := by cases ms <;> simp [masked, mapIdx_cons]
theorem unmasked_masked (h : ∀ m ∈ ms, m = []) : Unmasked (masked A ms) := fun v k => by
  obtain ⟨i, _, rfl⟩ := mem_mapIdx.1 k; cases e : ms[i]?; exacts [rfl, h _ (mem_of_getElem? e)]
theorem mem_bare {v} (h : v ∈ A) : { v with masks := [] } ∈ bare A := mem_map_of_mem h
variable [Setting] {m : Mask} {i n : ℕ} {η ξ : Axis → ℕ}
def Mask.On (m : Mask) (i : ℕ) : Prop := maskValue m.words i = 1
/-- On n entries it is a run of ones, and all entries equal its switch. -/
def Mask.Fits (m : Mask) (n : ℕ) : Prop :=
  (∃ k, ∀ i < n, maskValue m.words i = ind (i < k)) ∧ ∀ s ∈ m.switch, ∀ i < n, maskValue m.words i = maskValue s.2 0
theorem Mask.Fits.value (h : m.Fits n) (lt : i < n) : maskValue m.words i = ind (m.On i) := by
  obtain ⟨k, e⟩ := h.1; rw [Mask.On, e i lt, ind_eq_one]
theorem Mask.Fits.mono (h : m.Fits n) (le : i ≤ n) : m.Fits i :=
  ⟨h.1.imp fun _ e j l => e j (l.trans_le le), fun s k j l => h.2 s k j (l.trans_le le)⟩
theorem Mask.Fits.lower (h : m.Fits n) (lt : i < n) {j} (le : j ≤ i) (on : m.On i) : m.On j := by
  obtain ⟨k, e⟩ := h.1; rw [Mask.On, e _ (by omega), ind_eq_one] at *; omega
def Fitted (A : Axes) : Prop := ∀ v ∈ A, ∀ m ∈ v.masks, m.Fits v.size
/-- All masks of these axes are 1. -/
def Alive (A : Axes) (η : Axis → ℕ) : Prop := ∀ v ∈ A, ∀ m ∈ v.masks, m.On (η { v with masks := [] })
/-- The same at a list of indices. Single entries count only if whole. -/
def Opened (whole : Prop) (A : Axes) (is : List ℕ) : Prop := ∀ q ∈ A.zip is, 1 < q.1.size ∨ whole → ∀ m ∈ q.1.masks, m.On q.2
theorem Unmasked.fitted (h : Unmasked A) : Fitted A := fun v k m c => by simp [h v k] at c
theorem Unmasked.alive (h : Unmasked A) : Alive A η := fun v k m c => by simp [h v k] at c
theorem Unmasked.opened {w is} (h : Unmasked A) : Opened w A is := fun q k _ m c => by simp [h _ (of_mem_zip k).1] at c
theorem Fitted.sub (h : Fitted A) (s : B ⊆ A) : Fitted B := fun v k => h v (s k)
theorem Alive.sub (h : Alive A η) (s : B ⊆ A) : Alive B η := fun v k => h v (s k)
theorem Alive.many (h : Alive A η) : Alive (many A) η := h.sub (filter_subset_self _)
theorem fitted_append : Fitted (A ++ B) ↔ Fitted A ∧ Fitted B := forall_mem_append
theorem alive_append : Alive (A ++ B) η ↔ Alive A η ∧ Alive B η := forall_mem_append
theorem alive_congr (h : ∀ v ∈ bare A, η v = ξ v) : Alive A η ↔ Alive A ξ := forall₂_congr fun v k => by rw [h _ (mem_bare k)]
theorem alive_many (h : ∀ v ∈ A, 1 < v.size ∨ v.masks = []) : Alive (many A) η ↔ Alive A η :=
  ⟨fun a v k m c => a v (mem_filter.2 ⟨k, by simpa using (h v k).resolve_right (ne_nil_of_mem c)⟩) m c, .many⟩
theorem opened_map {w} : Opened w A ((bare A).map η) ↔ ∀ v ∈ A, 1 < v.size ∨ w → ∀ m ∈ v.masks, m.On (η { v with masks := [] }) := by
  rw [Opened, bare, map_map, ← map_prod_left_eq_zip, forall_mem_map]; rfl
theorem opened_true {w : Prop} (h : w) : Opened w A ((bare A).map η) ↔ Alive A η := by simp [opened_map, h, Alive]
theorem opened_false : Opened False A ((bare A).map η) ↔ Alive (many A) η := by simp [opened_map, Alive, many]
theorem opened_iff {w} (h : ∀ v ∈ A, 1 < v.size ∨ v.masks = []) : Opened w A ((bare A).map η) ↔ Alive A η :=
  opened_map.trans ⟨fun a v k m c => a v k (.inl ((h v k).resolve_right (ne_nil_of_mem c))) m c, fun a v k _ => a v k⟩
/-- By variables, which have the sizes of the axes. -/
theorem opened_masked {w} (e : sizes B = sizes A) :
    Opened w (masked A ms) (B.map η) ↔ ∀ q ∈ B.zip ms, 1 < q.1.size ∨ w → ∀ m ∈ q.2, m.On (η q.1) := by
  induction A generalizing B ms with
  | nil => cases B <;> simp [sizes, Opened, masked] at e ⊢
  | cons a A ih =>
    obtain _ | ⟨b, B⟩ := B; · cases e
    obtain ⟨e, e'⟩ := cons.inj e; have := ih (ms := ms.tail) e'
    unfold Opened at *; rw [masked_cons, map_cons, zip_cons_cons, forall_mem_cons, this]; dsimp only at e
    cases ms <;> simp [e]
theorem fitted_masked (e : sizes B = sizes A) (h : Fitted (masked A ms)) : ∀ q ∈ B.zip ms, ∀ m ∈ q.2, m.Fits q.1.size := by
  induction A generalizing B ms with
  | nil => cases B <;> simp [sizes] at e ⊢
  | cons a A ih =>
    obtain _ | ⟨b, B⟩ := B; · cases e
    obtain _ | ⟨x, ms⟩ := ms; · simp
    obtain ⟨e, e'⟩ := cons.inj e; rw [masked_cons, Fitted, forall_mem_cons] at h
    exact forall_mem_cons.2 ⟨(show b.size = a.size from e) ▸ h.1, ih e' h.2⟩
end Readable
