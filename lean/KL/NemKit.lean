-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemKit.lean: sums over axes, lines of weights, and sizes from the format. -/
import KL.NemCut
import KL.NemOnce
namespace KL.Nemotron
open Finset Function Spec
variable {W : World} {e e' : Env} {f : Env → ℤ} {w : Layer} {A A' : ℤ}

theorem val_sums (a : Ex) : ∀ vs e, (a.sums vs).val W e = sumOver vs (a.val W) e
  | [], _ => rfl
  | _ :: vs, _ => sum_congr rfl fun _ _ => val_sums a vs _
theorem ok_at (he : Ok e) {v : Var} {i} (hi : i ∈ range (v.top + 1)) : Ok (update e v i) := he.update (Nat.lt_succ_iff.1 (mem_range.1 hi))
theorem abs_sumOver (h : ∀ e, Ok e → |f e| ≤ A) : ∀ vs {e}, Ok e → |sumOver vs f e| ≤ volume (tops vs) * A
  | [], _, he => by simpa using h _ he
  | v :: vs, _, he => (abs_sum_le fun _ hi => abs_sumOver h vs (ok_at he (mem_range.2 hi))).trans_eq (by simp [mul_assoc])
theorem bits_congr {t : Cell} (h : vals e' t.ixs = vals e t.ixs) : t.bits W e' = t.bits W e := funext fun _ => by rw [Cell.bits, h, Cell.bits]
@[simp] theorem val_weights (i k ixs) : (weights i k ixs).val W e = W.weights i k (vals e ixs) := rfl
theorem val_times {i x k lines v} {X : ℕ → ℤ} (hx : ∀ j ≤ v.top, x.val W (update e v j) = X j) (hl : ∀ j, vals (update e v j) lines = vals e lines := by simp) :
    (times i x k lines v).val W e = line (v.top + 1) X (W.weights i k) (vals e lines) :=
  sum_congr rfl fun j hj => by simp [hx j (by simpa [Nat.lt_succ_iff] using hj), hl]
theorem line_le {n x l} {u : List ℕ → ℤ} (hx : ∀ j ≤ n, |x j| ≤ A) (hu : ∀ j ≤ n, |u (l ++ [j])| ≤ A') : |line (n + 1) x u l| ≤ (n + 1 : ℕ) * (A * A') :=
  abs_sum_le fun j _ => abs_mul_le (hx j (by omega)) (hu j (by omega))
macro "shape" : tactic => `(tactic| repeat first | exact .nil | refine .cons (by first | assumption | exact In.ok ‹_› _ | omega) ?_)
/-- The row that a block reads. -/
def Reads (B : Batch) (W : World) (a s n : ℕ) (x : Ex) (v : Var) (X : ℕ → ℕ → ℤ) (A : ℤ) : Prop :=
  ∀ e, In B a s n e → ∀ j ≤ v.top, x.val W (update e v j) = X (row B e) j ∧ |X (row B e) j| ≤ A
theorem names_form (t : Cell) : ∀ cs first, ∀ n ∈ (t.form first cs).names, n = t.table
  | [], _ => by simp [Cell.form, Ex.names]
  | _ :: cs, _ => List.forall_mem_cons.2 ⟨rfl, names_form t cs _⟩
/-- It reads none of these. -/
def Avoids (l : List Nm) (a : Ex) : Prop := ∀ n ∈ a.names, n ∉ l
variable {l : List Nm} {a b : Ex}
@[simp] theorem avoids_add : Avoids l (a + b) ↔ Avoids l a ∧ Avoids l b := List.forall_mem_append
@[simp] theorem avoids_mul : Avoids l (a * b) ↔ Avoids l a ∧ Avoids l b := List.forall_mem_append
@[simp] theorem avoids_sub : Avoids l (a - b) ↔ Avoids l a ∧ Avoids l b := List.forall_mem_append
@[simp] theorem avoids_sum {v} : Avoids l (.sum v a) ↔ Avoids l a := Iff.rfl
@[simp] theorem avoids_num {c} : Avoids l (.num c) := by simp [Avoids, Ex.names]
@[simp] theorem avoids_leaf {n ixs} : Avoids l (.leaf n ixs) ↔ n ∉ l := List.forall_mem_singleton
@[simp] theorem avoids_plane {t : Cell} {k} : Avoids l (t.plane k) ↔ t.table ∉ l := List.forall_mem_singleton
@[simp] theorem avoids_number {t : Cell} {k n} (h : t.table ∉ l) : Avoids l (t.number k n) := fun _ m => names_form t _ _ _ m ▸ h
end KL.Nemotron
