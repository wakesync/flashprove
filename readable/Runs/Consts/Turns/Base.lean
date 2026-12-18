-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Swift
open KL KL.Says KL.Eval.Int
namespace Consts
noncomputable def forceN {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f k.succ) n
noncomputable def force {α : Type} (x : ℤ) (f : ℤ → α) : α := Int.rec (fun n => forceN n fun k => f (.ofNat k)) (fun n => forceN n fun k => f (.negSucc k)) x
@[simp] theorem forceN_eq {α} (n) (f : ℕ → α) : forceN n f = f n := by cases n <;> rfl
@[simp] theorem force_eq {α} (x) (f : ℤ → α) : force x f = f x := by cases x <;> simp only [force, forceN_eq]
def near (A x : ℤ) : ℤ := (2 * A * x + Says.one) / (2 * Says.one)
def turned (z w : Turn) : ℕ → Turn | 0 => w | n + 1 => turned z (w.mul z) n
def first (base p : ℕ) : ℕ := Nat.sqrt^[6] ((2 ^ 80) ^ 64 / base ^ p)
def entry (base A t p : ℕ) : ℤ × ℤ := let w := turned (.of (first base p)) ⟨Says.one, 0, 0⟩ t; (near A w.re, near A w.im)
theorem column_at {A z} : ∀ n w (a : Array (ℤ × ℤ)) t, t < a.size + n → (Eval.Int.column A z n w a).getD t 0 =
    if t < a.size then a.getD t 0 else let v := turned z w (t - a.size); (near A v.re, near A v.im)
  | 0, _, _, _, h => (if_pos h).symm
  | n + 1, w, a, t, h => by
    rw [Eval.Int.column, column_at n _ _ t (by simp; omega), Array.size_push]
    rcases lt_trichotomy t a.size with k | rfl | k
    · simp [k, k.trans (Nat.lt_succ_self _), Array.getElem_push]
    · simp [turned, near]
    · rw [if_neg (by omega), if_neg (by omega), show t - a.size = t - (a.size + 1) + 1 by omega]; rfl
theorem angles_size (base A rows) : (angles base A rows).size = 64 * rows := by simp [angles]
theorem angles_at {base A rows k} (h : k < 64 * rows) : (angles base A rows)[k]? = some (entry base A (k / 64) (k % 64)) := by
  have := Nat.mod_lt k (show 0 < 64 by omega)
  have e := column_at (A := A) (z := .of (first base (k % 64))) rows ⟨Says.one, 0, 0⟩ #[] (k / 64) (by simp; omega)
  simp only [angles, Array.getElem?_map, Array.getElem?_range, h, if_true, Option.map_some, Array.getD_eq_getD_getElem? (xs := Array.map _ _), this, Option.getD_some]
  exact congrArg some e
/-- The entries are the nearest integers, and the sums of their squares lie within short on the first 1,024 rows and within long on all. -/
def fine (A short long : ℤ) (t : ℕ) (w : Turn) : Prop := let c := near A w.re; let s := near A w.im
  (2 * (|c * Says.one - A * w.re| + A * w.err) < Says.one ∧ 2 * (|s * Says.one - A * w.im| + A * w.err) < Says.one) ∧ 0 < c * c + s * s ∧ c * c + s * s ≤ if t < 1024 then short else long
instance (A a b t w) : Decidable (fine A a b t w) := by unfold fine; infer_instance
noncomputable def along (A short long : ℤ) (z : Turn) (n : ℕ) : ℕ → Turn → Bool := Nat.rec (fun _ _ => true)
  (fun _ ih t w => force w.re fun x => force w.im fun y => force w.err fun e => forceN t fun t => Bool.rec false (ih t.succ (Turn.mul ⟨x, y, e⟩ z)) (decide (fine A short long t ⟨x, y, e⟩))) n
theorem along_ok {A a b z} : ∀ n t w, along A a b z n t w → ∀ i < n, fine A a b (t + i) (turned z w i)
  | n + 1, t, w, h, i, k => by
    replace h : Bool.rec false (along A a b z n (t + 1) (w.mul z)) (decide (fine A a b t w)) = true := by simpa only [along, force_eq, forceN_eq] using h
    by_cases f : fine A a b t w; swap; · rw [decide_eq_false f] at h; cases h
    rw [decide_eq_true f] at h
    cases i; exact f
    simpa only [Nat.add_assoc, Nat.add_comm 1] using! along_ok n _ _ h _ (Nat.lt_of_succ_lt_succ k)
noncomputable def columnOk (base A rows : ℕ) (short long : ℤ) (p : ℕ) : Bool := forceN (first base p) fun m =>
  decide (m ^ 64 * base ^ p ≤ (2 ^ 80) ^ 64 ∧ (2 ^ 80) ^ 64 ≤ (m + 1) ^ 64 * base ^ p) && let z := Turn.of m
    force z.re fun x => force z.im fun y => force z.err fun e => along A short long ⟨x, y, e⟩ rows 0 ⟨Says.one, 0, 0⟩
#copy columnOk
end Consts
