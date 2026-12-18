-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Turns.Base
/- The tables of turns in bf16 are decided: both sides in one walk along a column. -/
open KL KL.Says KL.Says.Fix
namespace Consts
noncomputable def log (n : ℕ) : ℕ := forceN n fun n => Bool.rec n.log2 (Nat.add 48 (Nat.shiftRight n 48).log2) (Nat.ble 281474976710656 n)
theorem log_eq (n) : log n = n.log2 := by
  rw [log, forceN_eq]; cases e : Nat.ble _ n; rfl
  have h := Nat.le_of_ble_eq_true e; show 48 + (n >>> 48).log2 = _
  have k := (Nat.log2_eq_iff (n := n >>> 48) (by omega)).1 rfl
  rw [eq_comm, Nat.log2_eq_iff (by omega), Nat.add_assoc, Nat.pow_add, Nat.pow_add 2 48]; omega
/- Powers of 2 stay apart. -/
noncomputable def places (k : ℕ) (n : ℤ) : ℕ := log (Nat.shiftRight n.natAbs k) - 15
def digits (k s : ℕ) (n : ℤ) : ℤ := Int.shiftRight (n + n + 2 ^ (k + s)) (k + s + 1)
theorem quick_eq {j k} (h : j + k = 204) (n : ℤ) : Fix.quick (2 ^ j * n) = digits k (places k n) n * 2 ^ places k n := by
  have e : (2 ^ j * n).natAbs >>> 204 = Nat.shiftRight n.natAbs k := by
    rw [Int.natAbs_mul, Int.natAbs_pow, ← h, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ j]; exact congrArg (· >>> k) (Nat.mul_div_cancel_left _ (by positivity))
  rw [Fix.quick, e, ← log_eq, ← places, Int.shiftLeft_eq]; generalize places k n = s
  show _ = (n + n + 2 ^ (k + s)) >>> (k + s + 1) * _
  rw [Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow, show 205 + s = j + (k + s + 1) by omega, ← h, ← Int.mul_ediv_mul_of_pos (a := 2 ^ j) (n + n + _) _ (by positivity)]
  congr 2 <;> simp [Nat.shiftLeft_eq] <;> ring
noncomputable def clear (k : ℕ) (c r : ℤ) : Bool := force c fun c => force (c - r) fun a => force (c + r) fun b => forceN (places k a) fun s => forceN (places k b) fun t => force (digits k s a) fun m =>
  decide (m * 2 ^ (s - t) = digits k t b * 2 ^ (t - s)) && (Nat.ble s 55 && Nat.ble m.natAbs (2 ^ (55 - s)))
theorem clear_ok {j k c r} (e : j + k = 204) (h : clear k c r) : ∃ x, Fix.sure (2 ^ j * c) (2 ^ j * r) = some x := by
  simp only [clear, force_eq, forceN_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  refine ⟨_, if_pos ?_⟩; rw [← mul_sub, ← mul_add, quick_eq e, quick_eq e]
  generalize places k (c - r) = s, places k (c + r) = t at *; generalize digits k s _ = m, digits k t _ = n at *
  refine ⟨by rw [show s = s - t + min s t by omega, pow_add, ← mul_assoc, h.1, mul_assoc, ← pow_add]; congr 2; omega, ?_⟩
  rw [abs_mul, abs_pow, abs_two, show 55 = 55 - s + s by omega, pow_add, Int.abs_eq_natAbs]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2.2) (by positivity)
noncomputable def decided (a : ℤ) (g : ℤ × ℤ) (w : Turn) : Bool := force (w.err + a) (fun r => clear 76 w.re r && clear 76 w.im r) &&
  force (|g.1| * w.err + g.2 * Says.one) fun r => clear 204 (g.1 * w.re) r && clear 204 (g.1 * w.im) r
noncomputable def both (a : ℤ) (b : ℤ × ℤ) (z : Turn) (n : ℕ) : Turn → Bool := Nat.rec (fun _ => true)
  (fun _ ih w => force w.re fun x => force w.im fun y => force w.err fun e => Bool.rec false (ih (Turn.mul ⟨x, y, e⟩ z)) (decided a b ⟨x, y, e⟩)) n
theorem both_ok {a b z} : ∀ n w, both a b z n w → ∀ g ∈ [(2 ^ 128, a), b], ∀ u, (Fix.column g.1 g.2 z n w u).isSome
  | 0, _, _, _, _, _ => rfl
  | n + 1, w, h, g, m, u => by
    replace h : Bool.rec false (both a b z n (w.mul z)) (decided a b w) = true := by simpa only [both, force_eq] using h
    cases c : decided a b w <;> rw [c] at h; · cases h
    simp only [decided, force_eq, Bool.and_eq_true] at c
    have : let r := |g.1| * w.err + g.2 * Says.one; (∃ x, Fix.sure (g.1 * w.re) r = some x) ∧ ∃ x, Fix.sure (g.1 * w.im) r = some x := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl
      · rw [abs_of_pos (by positivity), Says.one, mul_comm a, ← mul_add]; exact c.1.imp (clear_ok rfl) (clear_ok rfl)
      · simpa only [pow_zero, one_mul] using c.2.imp (clear_ok (j := 0) rfl) (clear_ok (j := 0) rfl)
    obtain ⟨⟨x, i⟩, y, j⟩ := this
    rw [Fix.column, i, j]; exact both_ok n _ h g m _
noncomputable def spun (rows : ℕ) (r : Row) (p : ℕ) : Bool := (spin (angleTerm p r.position)).any fun z => (scaled 128 (.num 1)).any fun a => (scaled 128 (Row.gain ⟨r.position, r.head, 1, none⟩ p)).any fun b =>
  force z.re fun x => force z.im fun y => force z.err fun e => force a.2 fun a₂ => force b.1 fun b₁ => force b.2 fun b₂ => decide (a.1 = 2 ^ 128) && both a₂ (b₁, b₂) ⟨x, y, e⟩ rows ⟨Says.one, 0, 0⟩
theorem table_ok {rows r} (h : ∀ p < 64, spun rows r p) (j) : ∀ x ∈ (Bf16.tableOf rows j (Bf16.kindOf j r)).toList, x.isSome := by
  simp only [Bf16.tableOf, List.map_map, List.forall_mem_map, List.mem_range]; intro p m
  simp only [spun, force_eq, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨z, u, ⟨_, a⟩, v, b, w, ⟨⟩, k⟩ := h p m
  show (columnOf ..).isSome = true
  unfold columnOf Bf16.kindOf; split <;> simp only [u, v, w, Option.bind_some]
  exacts [both_ok _ _ k _ (.head _) _, both_ok _ _ k b (.tail _ (.head _)) _]
/-- One row turns. -/
theorem turns_ok {Z : Bf16.Frame} {r} (h : ∀ p < 64, spun Z.turns r p) (one : Z.rows.filter (·.position ≠ .none) = [r])
    (rest : Z.turning ∧ ∀ a ∈ Z.rows.map (Bf16.stillOf Z.turns), ∀ x ∈ a.toList, x.isSome) : Z.turnsOk := decide_eq_true fun _ => ⟨rest.1, by
  simp only [Bf16.Frame.made, Bf16.Frame.kinds, one, List.forall_mem_map, List.mem_eraseDups]
  intro j _ x m; cases List.mem_singleton.1 m; exact table_ok h j, rest.2⟩
def rope : Row := .read [1, 500000, 0, 128, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 0, 0]
#copy spun
end Consts
