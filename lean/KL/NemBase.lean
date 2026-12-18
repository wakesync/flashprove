-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemBase.lean: Nemotron's axes and names, and the rows of one slot. -/
import KL.SpecKit
import KL.SpecFold
namespace KL.Nemotron
open Finset Function Spec

namespace Axis
@[simps] def keyspan (B : Batch) : Var := ⟨B.spans - 1, 4⟩
@[simps] def key : Var := ⟨31, 5⟩
@[simps] def markspan (B : Batch) : Var := ⟨B.spans - 1, 13⟩
@[simps] def tile [Reach] [Fold] (B : Batch) : Var := ⟨cond Fold.on (B.spans * (Fold.half + 1)) (if B.spans ≤ Reach.spans then B.spans * (B.spans + 1) / 2 else if B.spans ≤ 48 then 792 else 1184) - 1, 19⟩
@[simps] def limb (count : ℕ) : Var := ⟨count - 1, 26⟩
@[simps] def d : Var := ⟨4095, 6⟩
@[simps] def tap : Var := ⟨3, 7⟩
@[simps] def group : Var := ⟨7, 8⟩
@[simps] def head : Var := ⟨15, 9⟩
@[simps] def channel : Var := ⟨63, 10⟩
@[simps] def side : Var := ⟨1, 11⟩
@[simps] def state : Var := ⟨127, 12⟩
@[simps] def mark : Var := ⟨31, 14⟩
@[simps] def keyHead : Var := ⟨1, 16⟩
@[simps] def query : Var := ⟨15, 17⟩
@[simps] def c : Var := ⟨127, 18⟩
@[simps] def latent : Var := ⟨1023, 20⟩
@[simps] def home : Var := ⟨7, 21⟩
@[simps] def expert : Var := ⟨63, 22⟩
@[simps] def pick : Var := ⟨21, 23⟩
@[simps] def neuron : Var := ⟨2687, 24⟩
@[simps] def shared : Var := ⟨5375, 25⟩
end Axis
@[simp] theorem card_name (B : Batch) : B.card.name = 0 := rfl
@[simp] theorem slot_name (B : Batch) : B.slot.name = 1 := rfl
@[simp] theorem span_name (B : Batch) : B.span.name = 2 := rfl
@[simp] theorem pos_name : pos.name = 3 := rfl
@[simp] theorem span_top (B : Batch) : B.span.top = B.spans - 1 := rfl
@[simp] theorem pos_top : pos.top = 31 := rfl

def each (fs : List Var) : List Ix := fs.map (.on [·])
/-- A token's tensor, and the same at the keys. -/
def tok (B : Batch) (fs : List Var) : List Ix := B.token ++ each fs
def earlier (B : Batch) (fs : List Var) : List Ix := [.on [B.card], .on [B.slot], .on [Axis.keyspan B, Axis.key]] ++ each fs
def row (B : Batch) (e : Env) : ℕ := 32 * e B.span + e pos
variable {B : Batch} {e e₀ : Env} {n : ℕ}
@[simp] theorem vals_each (fs) : vals e (each fs) = fs.map e := by simp [vals, each]
@[simp] theorem val_two (u v : Var) : (Ix.on [u, v]).val e = (v.top + 1) * e u + e v := by simp [Ix.val]
theorem row_eq : (radix [B.span, pos]).val e = row B e := val_two ..
@[simp] theorem vals_tok (fs) : vals e (tok B fs) = e B.card :: e B.slot :: row B e :: fs.map e := by simp [tok, Batch.token, row]
@[simp] theorem vals_earlier (fs) : vals e (earlier B fs) = e B.card :: e B.slot :: (32 * e (Axis.keyspan B) + e Axis.key) :: fs.map e := by simp [earlier]
@[simp] theorem update_other {u v : Var} {i} (h : u.name ≠ v.name) : update e v i u = e u := update_of_ne (fun x => h (congrArg Var.name x)) ..
@[simp] theorem row_update {v : Var} {i} (h : 2 ≠ v.name) (h' : 3 ≠ v.name) : row B (update e v i) = row B e := by simp [row, h, h']

/-- A place in the slot s of the card a, on a row under n. -/
structure In (B : Batch) (a s n : ℕ) (e : Env) : Prop where
  ok : Ok e
  card : e B.card = a
  slot : e B.slot = s
  row : row B e < n
variable {a s : ℕ}
theorem In.update (h : In B a s n e) {v : Var} {i} (hi : i ≤ v.top) (hv : 4 ≤ v.name := by simp) : In B a s n (update e v i) :=
  ⟨h.ok.update hi, by rw [update_other (by simp; omega), h.card], by rw [update_other (by simp; omega), h.slot], by rw [row_update (by omega) (by omega)]; exact h.row⟩
/-- The slot exists and has n rows. -/
def Has (B : Batch) (a s n : ℕ) : Prop := a ≤ B.card.top ∧ s ≤ B.slot.top ∧ n ≤ 32 * B.spans
theorem Has.index0 (h : Has B a s n) {P : ℕ → Prop} (H : ∀ e, In B a s n e → P (row B e)) : ∀ t < n, P t := fun t ht => by
  have r : row B (Function.update (Function.update (Function.update (Function.update (fun _ => 0) B.card a) B.slot s) B.span (t / 32)) pos (t % 32)) = t := by simp [row]; omega
  exact r ▸ H _ ⟨(((ok_zero.update h.1).update h.2.1).update (by have := h.2.2; simp; omega)).update (by simp; omega), by simp, by simp, r.symm ▸ ht⟩
theorem Has.index1 (h : Has B a s n) (u : Var) {P : ℕ → ℕ → Prop} (H : ∀ e, In B a s n e → P (row B e) (e u)) (hu : 4 ≤ u.name := by simp) : ∀ t < n, ∀ i ≤ u.top, P t i :=
  h.index0 fun e he i hi => by simpa [show 2 ≠ u.name by omega, show 3 ≠ u.name by omega] using H _ (he.update hi hu)
theorem Has.index2 (h : Has B a s n) (u v : Var) {P : ℕ → ℕ → ℕ → Prop} (H : ∀ e, In B a s n e → P (row B e) (e u) (e v)) (hu : 4 ≤ u.name ∧ u.name < v.name := by simp) :
    ∀ t < n, ∀ i ≤ u.top, ∀ j ≤ v.top, P t i j :=
  h.index1 u (fun e he i hi => by simpa [show 2 ≠ v.name by omega, show 3 ≠ v.name by omega, hu.2.ne] using H _ (he.update hi (by omega))) hu.1
theorem Has.index3 (h : Has B a s n) (u v w : Var) {P : ℕ → ℕ → ℕ → ℕ → Prop} (H : ∀ e, In B a s n e → P (row B e) (e u) (e v) (e w))
    (hu : (4 ≤ u.name ∧ u.name < v.name) ∧ v.name < w.name := by simp) : ∀ t < n, ∀ i ≤ u.top, ∀ j ≤ v.top, ∀ k ≤ w.top, P t i j k :=
  h.index2 u v (fun e he i hi => by simpa [show 2 ≠ w.name by omega, show 3 ≠ w.name by omega, hu.2.ne, (hu.1.2.trans hu.2).ne] using H _ (he.update hi (by omega))) hu.1
end KL.Nemotron
