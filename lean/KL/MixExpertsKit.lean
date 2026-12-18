-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixExpertsKit.lean: the k largest keys, the first on ties, and sums of powers of two. -/
import KL.SpecTotal
import KL.Bf16Nearest
namespace KL.Bf16.Mix
open Finset Spec
variable {n k m : ℕ} {key : ℕ → ℚ} {x : ℚ}

/-- The first goes before the second. -/
def Ahead (key : ℕ → ℚ) (a b : ℕ) : Prop := key b < key a ∨ key a = key b ∧ a < b
instance : DecidableRel (Ahead key) := fun _ _ => by unfold Ahead; infer_instance
/-- **The k largest of n keys**, the first on ties. -/
def leading (n k : ℕ) (key : ℕ → ℚ) : Finset ℕ := (range n).filter fun b => #{a ∈ range n | Ahead key a b} < k
def upTo (n : ℕ) (key : ℕ → ℚ) (x : ℚ) (m : ℕ) : Finset ℕ := (range n).filter fun a => x < key a ∨ key a = x ∧ a ≤ m
theorem leading_eq (h : #(upTo n key x m) = k) : leading n k key = upTo n key x m := filter_congr fun b hb => h ▸ ⟨fun c => by_contra fun d => c.not_ge (card_le_card fun a => by
    simp only [upTo, mem_filter, Ahead]; rintro ⟨u, v⟩; refine ⟨u, ?_⟩; rcases lt_trichotomy (key b) x with p | p | p
    exacts [.inl (v.elim p.trans fun v => v.1 ▸ p), v.imp (p ▸ ·) fun v => ⟨v.1.trans p.symm, v.2.trans_lt (not_le.1 fun q => d (.inr ⟨p, q⟩))⟩, absurd (.inl p) d]),
  fun c => card_lt_card ⟨fun a => by
    simp only [upTo, mem_filter, Ahead]; rintro ⟨u, v⟩; refine ⟨u, ?_⟩
    rcases c with c | ⟨rfl, c⟩ <;> rcases v with v | v; exacts [.inl (c.trans v), .inl (v.1 ▸ c), .inl v, .inr ⟨v.1, v.2.le.trans c⟩], fun s => by simpa [Ahead] using s (mem_filter.2 ⟨hb, c⟩)⟩⟩
theorem exists_edge (h : 0 < k ∧ k ≤ n) (key) : ∃ m < n, #(upTo n key (key m) m) = k := by
  let r b := #{a ∈ range n | Ahead key a b}
  have lt {a b} (ha : a < n) (c : Ahead key a b) : r a < r b := card_lt_card ⟨fun z => by
    simp only [mem_filter, Ahead] at c ⊢; rintro ⟨u, v⟩; refine ⟨u, ?_⟩
    rcases c with c | c <;> rcases v with v | v; exacts [.inl (c.trans v), .inl (v.1 ▸ c), .inl (c.1 ▸ v), .inr ⟨v.1.trans c.1, v.2.trans c.2⟩], fun s => by simpa [Ahead] using s (mem_filter.2 ⟨mem_range.2 ha, c⟩)⟩
  obtain ⟨m, hm, e⟩ := surj_on_of_inj_on_of_card_le (s := range n) (t := range n) (fun b _ => r b) (fun b hb => mem_range.2 ((card_lt_card ⟨filter_subset .., fun s => by simpa [Ahead] using s hb⟩).trans_eq (card_range n)))
    (fun a b ha hb e => by_contra fun d => by
      have : Ahead key a b ∨ Ahead key b a := by unfold Ahead; rcases lt_trichotomy (key a) (key b) with p | p | p <;> simp [p]; omega
      exact this.elim (fun c => (lt (mem_range.1 ha) c).ne e) fun c => (lt (mem_range.1 hb) c).ne' e) le_rfl (k - 1) (mem_range.2 (by omega))
  refine ⟨m, mem_range.1 hm, ?_⟩
  rw [show upTo n key (key m) m = insert m {a ∈ range n | Ahead key a m} from Finset.ext fun a => by
    simp only [upTo, mem_filter, mem_insert, Ahead]; by_cases c : a = m; exacts [by simp [c, mem_range.1 hm], by simp [c, le_iff_lt_or_eq]], card_insert_of_notMem (by simp [Ahead])]
  change r m + 1 = k; omega
/-- A set in rising order, and then the last number. -/
theorem exists_order {s : Finset ℕ} (h : s ⊆ range n) (n0 : 0 < n) : ∃ c : ℕ → ℕ, (∀ p, c p < n) ∧ (∀ p, p + 1 < #s → c p < c (p + 1)) ∧ (∀ p, #s ≤ p → c p = n - 1) ∧ (range #s).image c = s := by
  refine ⟨fun p => if l : p < #s then s.orderEmbOfFin rfl ⟨p, l⟩ else n - 1, fun p => ?_, fun p l => ?_, fun p l => dif_neg (by omega), Finset.ext fun a => ⟨?_, fun m => ?_⟩⟩
  · dsimp only; split_ifs; exacts [mem_range.1 (h (orderEmbOfFin_mem ..)), by omega]
  · dsimp only; rw [dif_pos l, dif_pos (by omega)]; exact (s.orderEmbOfFin rfl).strictMono (by simp)
  · simp only [mem_image, mem_range]; rintro ⟨p, l, rfl⟩; rw [dif_pos l]; exact orderEmbOfFin_mem ..
  obtain ⟨p, rfl⟩ : a ∈ Set.range (s.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
  exact mem_image.2 ⟨p, mem_range.2 p.2, dif_pos p.2⟩
theorem rising {c : ℕ → ℕ} (h : ∀ p, p + 1 < k → c p < c (p + 1)) : Set.InjOn c (range k) := by
  have (p d) (l : p + d + 1 < k) : c p < c (p + d + 1) := by induction d with | zero => exact h p l | succ d ih => exact (ih (by omega)).trans (h _ l)
  refine StrictMonoOn.injOn fun a _ b hb l => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt l; exact this a d (by simpa using hb)
theorem spell_set (P : ℕ → Prop) [DecidablePred P] (n) : spell (fun j => if P j then 1 else 0) 0 n = ∑ j ∈ (range n).filter P, 2 ^ j := by simp [spell, sum_filter]
theorem powers_inj {s t : Finset ℕ} (h : ∑ j ∈ s, (2 : ℤ) ^ j = ∑ j ∈ t, 2 ^ j) : s = t := geomSum_injective le_rfl (show ∑ j ∈ s, 2 ^ j = ∑ j ∈ t, 2 ^ j by exact_mod_cast h)
/-- Those over 0, and those at 0 up to m. -/
theorem spell_ranks {g : ℕ → ℚ} (hm : m < n) (z : g m = 0) : spell (fun j => 1 - (if g j < 0 then 1 else 0) - if g j = 0 then 1 else 0) 0 n + spell (fun j => if g j = 0 then 1 else 0) 0 m + 2 ^ m = ∑ j ∈ upTo n g 0 m, 2 ^ j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [upTo, ← spell_set, add_assoc, show spell _ 0 m + 2 ^ m = spell (fun j => if g j = 0 ∧ j ≤ m then 1 else 0) 0 (m + r + 1) by
    rw [add_right_comm, spell_add (m + 1), spell_succ, show spell _ (0 + (m + 1)) r = 0 from sum_eq_zero fun _ _ => by rw [if_neg (by omega), mul_zero], spell_congr (b := fun j => if g j = 0 ∧ j ≤ m then 1 else 0) (b' := fun j => if g j = 0 then 1 else 0) (first' := 0) fun k l => if_congr (and_iff_left (by omega)) rfl rfl]; simp [z]]
  simp only [spell, ← sum_add_distrib, ← mul_add, zero_add]
  exact sum_congr rfl fun j _ => congrArg _ (by rcases lt_trichotomy (g j) 0 with p | p | p; exacts [by simp [p, p.ne, p.not_gt], by simp [p], by simp [p, p.ne', p.not_gt]])
/-- Only the first n odd numbers add up to as little as the square of n. -/
theorem first_ones {b : ℕ → ℤ} (h : Bits b n) : (∑ j ∈ range n, b j) ^ 2 ≤ ∑ j ∈ range n, (2 * j + 1) * b j ∧ (∑ j ∈ range n, (2 * j + 1) * b j = (∑ j ∈ range n, b j) ^ 2 → ∃ k ≤ n, ∀ j < n, b j = if j < k then 1 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : Bits b n := fun j l => h j (by omega)
    obtain ⟨a, c⟩ := ih h'; have s := h'.sum
    rw [sum_range_succ, sum_range_succ]; rcases h n n.lt_succ_self with z | z <;> rw [z]
    · refine ⟨by simpa, fun e => (c (by simpa using e)).imp fun k y => ⟨by omega, fun j l => if p : j < n then y.2 j p else by rw [show j = n by omega, z, if_neg (by omega)]⟩⟩
    refine ⟨by nlinarith, fun e => ⟨n + 1, le_rfl, fun j l => (if_pos l).symm ▸ if p : j < n then ?_ else by rwa [show j = n by omega]⟩⟩
    have : ∑ j ∈ range n, (1 - b j) = 0 := by rw [sum_sub_distrib]; simp; nlinarith
    have := (sum_eq_zero_iff_of_nonneg fun j m => sub_nonneg.2 (h'.le (mem_range.1 m)).2).1 this j (mem_range.2 p); omega
theorem nearest_le (h : 0 ≤ x) : 0 ≤ nearest x ∧ nearest x ≤ 2 * x := by
  have := (nearest_is x).2 0 ⟨0, 0, by simp⟩; rw [sub_zero, abs_of_nonneg h, abs_le] at this; constructor <;> linarith
end KL.Bf16.Mix
