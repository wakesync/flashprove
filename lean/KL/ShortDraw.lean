-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ShortDraw.lean: the draw by bytes meets a place where two arrays differ. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import KL.ShortLaw
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve
open scoped NNRat
variable {counts : List ℕ}
theorem byteOf_bits (raw : Raw) (l b : ℕ) : byteOf (raw l) b = Nat.ofBits fun t : Fin 8 => tossBits raw (l, 8 * b + t) := by
  rw [byteOf, show 256 = 2 ^ 8 from rfl, ← Nat.ofBits_testBit]
  refine congrArg _ (funext fun t => ?_)
  rw [Nat.testBit_div_two_pow, tossBits]
  congr 2 <;> omega
/-- Where bit t of digit b lies. -/
def digitBit (packed : Bool) (b t : ℕ) : ℕ := let o := 96 * (b / 128) + b % 128
  if packed then if b % 128 < 96 then 8 * o + t else 8 * (o - 96 + 32 * (t / 2)) + (6 + t % 2) else 8 * b + t
theorem digitBit_inj {packed : Bool} {a b x y : ℕ} (hx : x < if packed then 6 else 8) (hy : y < if packed then 6 else 8) (q : digitBit packed a x = digitBit packed b y) : a = b ∧ x = y := by
  cases packed <;> simp only [digitBit, Bool.false_eq_true, if_true, if_false] at * <;> (try split_ifs at q) <;> omega
theorem digitBit_lt {packed : Bool} {a x n : ℕ} (hx : x < if packed then 6 else 8) (h : a < n) : digitBit packed a x < 8 * digitBytes packed n := by
  cases packed <;> simp only [digitBit, digitBytes, Bool.false_eq_true, if_true, if_false] at * <;> (try split_ifs) <;> omega
theorem digitAt_bits (packed : Bool) (raw : Raw) (l b : ℕ) : digitAt packed (byteOf (raw l)) b = Nat.ofBits fun t : Fin (if packed then 6 else 8) => tossBits raw (l, digitBit packed b t) := by
  cases packed; · exact byteOf_bits ..
  show _ = Nat.ofBits fun t : Fin 6 => _
  simp only [digitAt, digitBit, if_true, byteOf_bits]
  have le a := Bool.toNat_le (tossBits raw a)
  have parts o : let f (t : ℕ) := (tossBits raw (l, 8 * o + t)).toNat; let x := Nat.ofBits fun t : Fin 8 => tossBits raw (l, 8 * o + t)
      x % 64 = f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 ∧ x / 64 = f 6 + 2 * f 7 := by
    have := le (l, 8 * o); have := le (l, 8 * o + 1); have := le (l, 8 * o + 2); have := le (l, 8 * o + 3); have := le (l, 8 * o + 4); have := le (l, 8 * o + 5)
    simp [Nat.ofBits_succ]; omega
  split
  · rw [(parts _).1]; simp [Nat.ofBits_succ]; omega
  · obtain ⟨o, e⟩ : ∃ o, 96 * (b / 128) + b % 128 = o + 96 := ⟨96 * (b / 128) + b % 128 - 96, by omega⟩
    simp only [(parts _).2]; simp [Nat.ofBits_succ, e]; omega
open Classical in
theorem offsets_count {g G j e N : ℕ} (N0 : 0 < N) (hg : g ∣ N) (size : ℕ → ℕ) (B : Finset ℕ) (hB : ∀ x ∈ B, x / g < G ∧ x % g < size (x / g)) (many : e < #B) :
    (#{ω : Fin j × Fin G → Fin N | ∀ γ, g * γ.2 + ω γ % g % size γ.2 ∉ B} : ℚ≥0) ≤ (((g - 1 : ℕ) : ℚ≥0) / g) ^ (j * (e + 1)) * Fintype.card (Fin j × Fin G → Fin N) := by
  have g0 : 0 < g := Nat.pos_of_dvd_of_pos hg N0
  have g1 := Nat.le_of_dvd N0 hg
  obtain rfl | j0 := j.eq_zero_or_pos
  · rw [zero_mul, pow_zero, one_mul]; exact_mod_cast card_le_univ _
  let ι := {z : (Fin j × Fin G) × Fin g // z.2 % size z.1.2 = z.2}
  have lt (w n : ℕ) : w % g % n < g := (Nat.mod_le _ _).trans_lt (Nat.mod_lt _ g0)
  have := Blocks.groups_miss_of_lt (ι := ι) (W := Fin N) (·.1.1) (fun γ w => ⟨(γ, ⟨_, lt w (size γ.2)⟩), Nat.mod_mod _ _⟩) (N / g) (fun z => by
      refine (fiber_ge N z.1.2.2).trans (le_trans (card_le_card fun x hx => mem_image.2 ⟨⟨x, mem_range.1 (mem_filter.1 hx).1⟩, ?_, rfl⟩) (card_image_le (f := Fin.val)))
      simp only [mem_filter, mem_univ, true_and]
      exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only [(mem_filter.1 hx).2, z.2]))))
    (Z := {z | g * z.1.1.2 + z.1.2 ∈ B}) (e := j * (e + 1) - 1) (by
      refine lt_of_lt_of_le (b := #((univ : Finset (Fin j)) ×ˢ B)) ?_ (le_trans (card_le_card fun x hx => ?_) (card_image_le (f := fun z : ι => (z.1.1.1, g * z.1.1.2 + z.1.2))))
      · rw [card_product, card_univ, Fintype.card_fin]
        exact (Nat.sub_one_lt (by positivity)).trans_le (Nat.mul_le_mul_left _ many)
      · have h := (mem_product.1 hx).2
        exact mem_image.2 ⟨⟨((x.1, ⟨_, (hB _ h).1⟩), ⟨_, Nat.mod_lt x.2 g0⟩), Nat.mod_eq_of_lt (hB _ h).2⟩, mem_filter.2 ⟨mem_univ _, by simpa only [Nat.div_add_mod] using h⟩, Prod.ext rfl (Nat.div_add_mod _ _)⟩)
  rw [Nat.sub_one_add_one (by positivity), Fintype.card_fin] at this
  simp only [mem_filter, mem_univ, true_and] at this
  have q : ((g - 1 : ℕ) : ℚ≥0) / g = (N - N / g : ℕ) / (N : ℕ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    norm_cast
    rw [Nat.sub_mul, Nat.sub_mul, Nat.div_mul_cancel hg, one_mul, mul_comm]
  rw [q, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  norm_cast; convert this
theorem offsets_catch {g G j e l n : ℕ} {packed} (hg : g ∣ digitTop packed) (room : digitBytes packed n ≤ 32 * counts.getD l 0) (size : ℕ → ℕ) (B : Finset ℕ) (hB : ∀ x ∈ B, x / g < G ∧ x % g < size (x / g)) (many : e < #B)
    (byte : Fin j × Fin G → ℕ) (inj : Injective byte) (ins : ∀ γ, byte γ < n) :
    Pr counts (fun raw => ∀ γ, g * γ.2 + digitAt packed (byteOf (raw l)) (byte γ) % g % size γ.2 ∉ B) ≤ up ((((g - 1 : ℕ) : ℚ≥0) / g) ^ (j * (e + 1))) := by
  classical
  have one : Injective fun z : (Fin j × Fin G) × Fin (if packed then 6 else 8) => (l, digitBit packed (byte z.1) z.2) := fun a b q => by
    have := digitBit_inj a.2.2 b.2.2 (Prod.ext_iff.1 q).2
    exact Prod.ext (inj this.1) (Fin.ext this.2)
  simp only [digitAt_bits]
  refine Pr_fiber _ one (fun z => (digitBit_lt z.2.2 (ins z.1)).trans_le (by dsimp only; omega)) (fun X => ∀ γ, g * γ.2 + (Nat.ofBits fun t : Fin (if packed then 6 else 8) => X (l, digitBit packed (byte γ) t)) % g % size γ.2 ∉ B) fun X => ?_
  let φ := (Equiv.curry (Fin j × Fin G) (Fin (if packed then 6 else 8)) Bool).trans ((Equiv.refl _).arrowCongr (Law.digits _))
  rw [Fintype.card_congr φ, card_equiv φ (t := {ω | ∀ γ, g * γ.2 + ω γ % g % size γ.2 ∉ B}) fun b => by
    simp only [mem_filter, mem_univ, true_and, fun γ t => one.extend_apply b X (γ, t)]; rfl]
  convert offsets_count (j := j) (N := 2 ^ _) (Nat.two_pow_pos _) hg size B hB many
namespace Lot
theorem tiled {Q x : ℕ} (hx : x < Q) : ∀ {q ds}, tile Q q ds → q ≤ x → ∃ d ∈ ds, ∃ c < d.J1 * d.J2, ∃ i < d.w, x = d.q0 + c * d.w + i
  | q, [], h, _ => by have := of_decide_eq_true h; omega
  | q, d :: ds, h, le => by
    rw [tile, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases a : q + d.J1 * d.J2 * d.w ≤ x
    · exact (tiled hx h.2 a).imp fun _ b => ⟨.tail _ b.1, b.2⟩
    · have := Nat.div_add_mod' (x - q) d.w
      exact ⟨d, .head _, _, Nat.div_lt_of_lt_mul (m := x - q) (n := d.w) (by rw [mul_comm]; omega), _, Nat.mod_lt (x - q) (Nat.pos_of_ne_zero fun z => by rw [z] at a; omega), by omega⟩
theorem number_lt {d : Lot} (ok : d.ok) {c i} (hc : c < d.J1 * d.J2) (hi : d.g * i < d.A) : d.q0 + c * d.w + i < d.Q := by
  obtain ⟨-, a, b⟩ := of_decide_eq_true ok
  have := Nat.lt_of_mul_lt_mul_left (hi.trans_le a)
  have := Nat.mul_le_mul_right d.w (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at this; omega
theorem pair_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at this; omega
theorem pair_div {a b n : ℕ} (hb : b < n) : (a * n + b) / n = a ∧ (a * n + b) % n = b :=
  ⟨by rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add], by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hb]⟩
/-- Places that pass at all drawn places and where there is no place pass at all but e. -/
theorem catches {S g j Q e l n : ℕ} {parts : List Lot} {packed} (hg : g ∣ digitTop packed) (fit : digitBytes packed n ≤ 32 * counts.getD l 0) (ok : ∀ d ∈ parts, d.ok ∧ [d.S, d.g, d.Q] = [S, g, Q]) (cover : tile Q 0 parts) (room : j * Q * S ≤ n)
    (B : Finset ℕ) (inside : B ⊆ range (S * Q * g)) (many : e < #B) :
    Pr counts (fun raw => ∀ d ∈ parts, ∀ s < S, ∀ c < d.J1 * d.J2, (∀ k < j, ∀ i, g * i < d.A → d.column s c (d.drawn i (digitAt packed (byteOf (raw l)) (d.byte s c k i))) ∉ B) ∧
      ∀ t < g * d.w, d.A ≤ t → d.column s c t ∉ B) ≤ up ((((g - 1 : ℕ) : ℚ≥0) / g) ^ (j * (e + 1))) := by
  classical
  have g0 : 0 < g := Nat.pos_of_dvd_of_pos hg (Nat.two_pow_pos _)
  by_cases holes : ∀ d ∈ parts, ∀ s < S, ∀ c < d.J1 * d.J2, ∀ t < g * d.w, d.A ≤ t → d.column s c t ∉ B
  swap; · exact (Pr_mono fun raw h => holes fun d a s b c u => (h d a s b c u).2).trans (Pr_false.trans_le zero_le)
  simp only [List.cons.injEq, and_true] at ok
  let has (γ n : ℕ) : Prop := ∃ d ∈ parts, ∃ c < d.J1 * d.J2, ∃ i, γ % Q = d.q0 + c * d.w + i ∧ n = min g (d.A - g * i)
  have low (γ : Fin (S * Q)) : γ / Q < S ∧ γ % Q < Q := ⟨Nat.div_lt_of_lt_mul (mul_comm S Q ▸ γ.2), Nat.mod_lt _ (Nat.pos_of_mul_pos_left γ.pos)⟩
  have col d (hd : d ∈ parts) γ c i (q : γ % Q = d.q0 + c * d.w + i) t : d.column (γ / Q) c (g * i + t) = g * γ + t := by
    rw [column, (ok d hd).2.2.1, (ok d hd).2.2.2, ← add_assoc, mul_comm g, ← add_mul, add_assoc, ← q, Nat.div_add_mod', mul_comm]
  have hB x (hx : x ∈ B) : x / g < S * Q ∧ x % g < Nat.findGreatest (has (x / g)) g := by
    have a := Nat.div_lt_of_lt_mul (mul_comm g _ ▸ mem_range.1 (inside hx))
    obtain ⟨d, hd, c, hc, i, hi, q⟩ := tiled (low ⟨_, a⟩).2 cover zero_le
    have m := Nat.mod_lt x g0
    have : g * i + x % g < d.A := not_le.1 fun z => holes d hd _ (low ⟨_, a⟩).1 c hc _ (by rw [mul_comm, mul_comm g]; exact pair_lt hi m) z (by rwa [col d hd _ c i q, Nat.div_add_mod])
    exact ⟨a, lt_of_lt_of_le (by omega) (Nat.le_findGreatest (min_le_left _ _) ⟨d, hd, c, hc, i, q, rfl⟩)⟩
  refine (Pr_mono fun raw h γ m => ?_).trans (offsets_catch (l := l) hg fit (fun γ => Nat.findGreatest (has γ) g) B hB many (fun γ => (γ.1 * Q + γ.2 % Q) * S + γ.2 / Q) (fun a b q => ?_)
    fun γ => (pair_lt (pair_lt γ.1.2 (low γ.2).2) (low γ.2).1).trans_le room)
  · have z := (hB _ m).2
    rw [mul_comm g, (pair_div ((Nat.mod_le _ _).trans_lt (Nat.mod_lt _ g0))).1] at z
    obtain ⟨d, hd, c, hc, i, q, n⟩ := Nat.findGreatest_of_ne_zero rfl (Nat.ne_zero_of_lt z)
    refine (h d hd _ (low γ.2).1 c hc).1 _ γ.1.2 i (by omega) ?_
    rwa [drawn, byte, (ok d hd).2.1, (ok d hd).2.2.1, (ok d hd).2.2.2, col d hd _ c i q, ← q, ← n]
  · simp only [mul_comm _ S, mul_comm _ Q, digit_eq (low _).1 (low _).1, digit_eq (low _).2 (low _).2] at q
    exact Prod.ext (Fin.ext q.1.1) (Fin.ext (by rw [← Nat.div_add_mod a.2 Q, q.2, q.1.2, Nat.div_add_mod]))
variable {d : Lot} (β : ℕ → ℕ)
theorem lt_groups (ok : d.ok) {i} : i < d.groups ↔ d.g * i < d.A := by
  have g0 : 0 < d.g := Nat.pos_of_dvd_of_pos (of_decide_eq_true ok).1 (by norm_num)
  rw [groups, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le g0, add_one_mul, mul_comm]; omega
theorem drawn_lt (ok : d.ok) {i} (hi : d.g * i < d.A) (v) : d.drawn i v < d.A := by
  have g0 : 0 < d.g := Nat.pos_of_dvd_of_pos (of_decide_eq_true ok).1 (by norm_num)
  have := Nat.mod_lt (v % d.g) (show 0 < min d.g (d.A - d.g * i) by omega)
  unfold drawn; omega
theorem place_lt (ok : d.ok) {r} (h : r < d.rows) : d.place β r < d.places := by
  have a := Nat.div_lt_of_lt_mul (h.trans_eq (mul_comm ..))
  have b := Nat.div_lt_of_lt_mul (a.trans_eq (mul_comm ..))
  exact pair_lt (pair_lt (Nat.div_lt_of_lt_mul (b.trans_eq (mul_comm ..))) (drawn_lt ok ((lt_groups ok).1 (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)))) _))
    (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt b)))
theorem place_at {s j1 j2 k i} (h1 : j1 < d.J1) (h2 : j2 < d.J2) (hk : k < d.j) (hi : i < d.groups) :
    d.place β ((((s * d.J1 + j1) * d.J2 + j2) * d.j + k) * d.groups + i) = ((s * d.J1 + j1) * d.A + d.drawn i (β (d.byte s (j1 * d.J2 + j2) k i))) * d.J2 + j2 := by
  simp only [place, pair_div h1, pair_div h2, pair_div hk, pair_div hi]
end Lot
end KL
