-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecLate.lean: a branch with exact rules and weights that are bf16 numbers, and what it owes. -/
import KL.SpecExact
import KL.SpecLayout
namespace KL.Spec
open Finset Ends

/-- Limb h of the number with these 16 bits. -/
def limbOf (word h : ℕ) : ℤ := let shift := word / 128 % 256 - 1
  if h = shift / 64 then (-1) ^ (word / 2 ^ 15) * (word % 2 ^ 15 - 128 * shift) * 2 ^ (shift % 64) else 0
/-- What four limbs spell, in units of 2 ^ -133. -/
def limbed (x : ℕ → ℤ) : ℤ := ∑ h ∈ range 4, 2 ^ (64 * h) * x h
/-- Weights whose entries are bf16 numbers in a range, and multiples of 2 ^ -unit. The limb is their last index. -/
structure Among where
  (layer : ℕ) (key : String) (ixs : List Ix)
  least : ℤ := 1 - 2 ^ 128
  most : ℤ := 2 ^ 128 - 1
  unit : ℕ := 133
def Among.has (q : Among) (word : ℕ) : Bool := let x := limbed (limbOf word); q.least * 2 ^ 133 ≤ x ∧ x ≤ q.most * 2 ^ 133 ∧ x % 2 ^ (133 - q.unit) = 0
def Among.Holds (q : Among) (w : Tensors) : Prop := ∀ e, Ok e → ∃ word < 2 ^ 16, q.has word ∧ ∀ h < 4, w q.layer q.key (vals e q.ixs ++ [h]) = limbOf word h
theorem abs_limbOf {word} (hw : word < 2 ^ 16) (h) : |limbOf word h| < 2 ^ 71 := by
  unfold limbOf; dsimp only; split_ifs; swap; · simp
  refine (abs_mul_le (abs_mul_le (A := 1) (B := 255) (by simp) (abs_le.2 (by omega))) ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (show _ ≤ 63 by omega)))).trans_lt (by norm_num)
/-- Rules that give tensors their ranges, or other rules, whatever else holds. -/
structure Bound where
  (needs gives : Rules)
def Bound.Holds (q : Bound) (D : Data) : Prop := ∀ W, Based D W → q.needs.Hold W → q.gives.Hold W
def Plate.lane (t : Plate) : Var := match t.cell.ixs.getLast? with | some (.on [v]) => v | _ => ⟨0, 0⟩
/-- As One, where the rules hold in all lanes. -/
def Plate.Wide (t : Plate) : Prop := ∀ L L' e (s s' : Bool), Ok e → (∀ n ∉ t.cell.table :: t.inner, L' n = L n) →
  (∀ l ≤ t.lane.top, let e' := Function.update e t.lane l; t.own.At L e' ∧ t.own.At L' e' ∧ (if s then t.more else t.loose).At L e' ∧ (if s' then t.more else t.loose).At L' e') →
  (∀ a ∈ t.outs, a.val L' e = a.val L e) ∧ (s → s' → ∀ k < t.width, t.cell.bits L' e k = t.cell.bits L e k)
/-- The same, where it rests on public tensors. -/
def Plate.WideOn (t : Plate) (D long : Data) : Prop := ∀ W W' L L' e (s s' : Bool), Based D W ∧ Beside long W L → Based D W' ∧ Beside long W' L' → Ok e → (∀ n ∉ t.cell.table :: t.inner, L' n = L n) →
  (∀ l ≤ t.lane.top, let e' := Function.update e t.lane l; t.own.At L e' ∧ t.own.At L' e' ∧ (if s then t.more else t.loose).At L e' ∧ (if s' then t.more else t.loose).At L' e') →
  (∀ a ∈ t.outs, a.val L' e = a.val L e) ∧ (s → s' → ∀ k < t.width, t.cell.bits L' e k = t.cell.bits L e k)
theorem Plate.Wide.on {t : Plate} (h : t.Wide) {D long} : t.WideOn D long := fun _ _ L L' e s s' _ _ => h L L' e s s'
theorem Plate.One.wide {t : Plate} (h : t.One) : t.Wide := fun L L' e s s' he a b => by
  have b := b _ (he t.lane); simp only [Function.update_eq_self] at b
  have k := h L L' e he a b.1 b.2.1 (by cases s; exacts [.inl b.2.2.1, .inr b.2.2.1]) (by cases s'; exacts [.inl b.2.2.2, .inr b.2.2.2])
  exact ⟨k.1, by rintro rfl rfl; exact k.2 b.2.2.1 b.2.2.2⟩
/-- The one-time program also shows sets; a batch also has long public tensors, exact rules, plates and bounds. -/
structure Late extends Branch where
  sets : List Among
  longData : Data
  exact : Both
  plates : List Plate
  bounds : List Bound := []
/-- What its laws rest on. -/
def Late.Lawful (b : Late) (E : Data) : Prop := (∀ w, b.Format w → ∀ q ∈ b.sets, q.Holds w) ∧ (∀ t ∈ b.plates, t.WideOn (b.data ++ E) b.longData) ∧ ∀ q ∈ b.bounds, q.Holds (b.data ++ E)
/-- **What it owes for soundness.** The laws on limbs and bits follow from the sets. -/
structure Late.Forced (b : Late) (Z : Terms) (slots verdicts : ℕ) : Prop where
  format : ∀ W, Based b.onceData W → b.once.Hold W → (∀ q ∈ b.sets, q.Holds W.weights) → b.Format W.weights
  sets : ∀ w, b.Format w → ∀ q ∈ b.sets, q.Holds w
  one : ∀ t ∈ b.tabs, t.One b.data b.Format
  single : ∀ t ∈ b.plates, t.Wide
  claim : ∀ W slot prompt reply, slot < slots → (request prompt reply).Valid Z → Owns Z W ((request prompt reply).own Z slot) →
    Based b.data W → b.Format W.weights → b.rules.Hold W → b.exact.Met b.longData W → b.claim W.weights prompt reply
  right : ∀ W W' slot prompt reply verdict, slot < slots → verdict < verdicts → (request prompt reply).Valid Z → Owns Z W ((request prompt reply).own Z slot) →
    Owns Z W' (unveilOwn slot verdict) → (∀ n, n.kind ≠ .own → W' n = W n) → Based b.data W → Based b.data W' → b.Format W.weights →
    b.rules.Hold W → b.rules.Hold W' → b.exact.Met b.longData W → b.IsRight W.weights W.guard prompt reply verdict
/-- **The same under any layout.** -/
structure Late.Packs (b : Late) (B : Batch) (Z : Terms) (verdicts : ℕ) : Prop where
  format : ∀ W, Based b.onceData W → b.once.Hold W → (∀ q ∈ b.sets, q.Holds W.weights) → b.Format W.weights
  sets : ∀ w, b.Format w → ∀ q ∈ b.sets, q.Holds w
  one : ∀ L, B.admits L → ∀ t ∈ b.tabs, t.One (b.data ++ B.layout L) b.Format
  single : ∀ t ∈ b.plates, t.Wide
  claim : ∀ L W i prompt reply, B.admits L → i < B.cards * B.slots * B.spans → (request prompt reply).Valid Z → Owns Z W ((request prompt reply).ownAt Z B.spans i) →
    Based (b.data ++ B.layout L) W → b.Format W.weights → b.rules.Hold W → b.exact.Met b.longData W → b.claim W.weights prompt reply
  right : ∀ L W W' i prompt reply verdict, B.admits L → i < B.cards * B.slots * B.spans → verdict < verdicts → (request prompt reply).Valid Z → Owns Z W ((request prompt reply).ownAt Z B.spans i) →
    Owns Z W' (unveilOwn i verdict) → (∀ n, n.kind ≠ .own → W' n = W n) → Based (b.data ++ B.layout L) W → Based (b.data ++ B.layout L) W' → b.Format W.weights →
    b.rules.Hold W → b.rules.Hold W' → b.exact.Met b.longData W → b.IsRight W.weights W.guard prompt reply verdict
variable {q : Among} {w : Tensors} {e : Env} (h : q.Holds w) (he : Ok e)
include h he
theorem Among.Holds.limbs : ∀ k < 4, |w q.layer q.key (vals e q.ixs ++ [k])| < 2 ^ 71 := fun k hk => let ⟨_, a, _, b⟩ := h e he; b k hk ▸ abs_limbOf a k
theorem Among.Holds.range : let x := limbed fun k => w q.layer q.key (vals e q.ixs ++ [k]); q.least * 2 ^ 133 ≤ x ∧ x ≤ q.most * 2 ^ 133 ∧ x % 2 ^ (133 - q.unit) = 0 := by
  obtain ⟨_, -, a, b⟩ := h e he
  rw [limbed, sum_congr rfl fun k m => by rw [b k (mem_range.1 m)]]; exact of_decide_eq_true a
/-- Multiples of 2 ^ (64 j + r) have no limbs under j, and 2 ^ r divides limb j. -/
theorem Among.Holds.short {j r} (k : 133 - q.unit = 64 * j + r) (hr : 7 ≤ r ∧ r < 64) (hj : j < 4) : let x k := w q.layer q.key (vals e q.ixs ++ [k]); (∀ i < j, x i = 0) ∧ ∃ y : ℤ, x j = 2 ^ r * y ∧ |y| ≤ 2 ^ (71 - r) := by
  have z := (h.range he).2.2; have s := h.limbs he
  obtain ⟨word, hw, -, b⟩ := h e he
  have one (i) (hi : i < 4) : w q.layer q.key (vals e q.ixs ++ [i]) = 0 ∨ (2 : ℤ) ^ (64 * j + r) ∣ 2 ^ (64 * i) * w q.layer q.key (vals e q.ixs ++ [i]) := by
    by_cases c : i = (word / 128 % 256 - 1) / 64; swap; · exact .inl (by rw [b i hi, limbOf, if_neg c])
    rw [k, limbed, sum_eq_single_of_mem i (mem_range.2 hi) fun a m n => by rw [b a (mem_range.1 m), limbOf, if_neg (c ▸ n), mul_zero]] at z
    exact .inr (Int.dvd_of_emod_eq_zero z)
  refine ⟨fun i hi => (one i (by omega)).elim id fun d => Int.eq_zero_of_abs_lt_dvd ?_ (s i (by omega)), ?_⟩
  · exact (mul_dvd_mul_iff_left (two_pow_pos (64 * i)).ne').1 (.trans (by rw [← pow_add]; exact pow_dvd_pow 2 (by omega)) d)
  obtain ⟨y, d⟩ : (2 : ℤ) ^ r ∣ w q.layer q.key (vals e q.ixs ++ [j]) := (one j hj).elim (· ▸ dvd_zero _) fun d => (mul_dvd_mul_iff_left (two_pow_pos (64 * j)).ne').1 (by rwa [← pow_add])
  have := s j hj
  rw [d, abs_mul, abs_of_pos (two_pow_pos r), show (2 : ℤ) ^ 71 = 2 ^ r * 2 ^ (71 - r) by rw [← pow_add]; congr 1; omega] at this
  exact ⟨y, d, (lt_of_mul_lt_mul_left this (two_pow_pos r).le).le⟩
theorem Among.Holds.bit (k : q.least = 0 ∧ q.most = 1 ∧ q.unit = 0) : let x := limbed fun k => w q.layer q.key (vals e q.ixs ++ [k]); x = 0 ∨ x = 2 ^ 133 := by
  have := h.range he; simp only [k] at this ⊢; omega
theorem Among.Holds.bit_limbs (k : q.least = 0 ∧ q.most = 1 ∧ q.unit = 0) : let x k := w q.layer q.key (vals e q.ixs ++ [k]); x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ (x 1 = 0 ∨ x 1 = 2 ^ 69) := by
  have z := h.bit he k; have s := h.limbs he 0 (by omega)
  obtain ⟨word, hw, -, b⟩ := h e he
  simp only [limbed, sum_range_succ, sum_range_zero, b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega), abs_lt] at z s ⊢
  have two : limbOf word 2 = 0 ∨ 128 ≤ |limbOf word 2| := by
    unfold limbOf; dsimp only; split_ifs with c; swap; · exact .inl rfl
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (two_pow_pos _), abs_of_pos (by omega)]
    exact .inr (le_trans (by omega) (le_mul_of_one_le_right (by omega) (two_pow_pos _)))
  have one (i j) (n : i ≠ j) : limbOf word i = 0 ∨ limbOf word j = 0 := by unfold limbOf; dsimp only; split_ifs <;> first | omega | simp
  have := one 0 1; have := one 0 2; have := one 0 3; have := one 1 2; have := one 1 3; have := one 2 3
  rw [le_abs] at two; omega
end KL.Spec
