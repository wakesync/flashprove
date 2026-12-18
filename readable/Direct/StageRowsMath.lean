-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From sums over a table to its entries: bits, zeros and entry constraints. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Direct.Slab
import Protocol.Table
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable
open Finset KL
section
variable {R : Type} [CommRing R]
/-- A form and an entry constraint at the first w planes x. -/
def Form.at (f : Form) (w : ℕ) (x : ℕ → R) : R := ∑ i ∈ range w, ((f.coef i).num : R) * x i + (f.const.num : R)
def ruleAt (rule : EntryRule) (w : ℕ) (x : ℕ → R) : R := (rule.map fun q => q.1.at w x * q.2.at w x).sum
/-- The weight of a product of forms on G(i, j). -/
def cell (q : Form × Form) (i j : ℕ) : R := ((q.1.coef i).num : R) * (q.2.coef j).num + ((q.2.coef i).num : R) * (q.1.coef j).num +
  2 * (if i = j then 1 else 0) * (((q.1.coef i).num : R) * q.2.const.num + ((q.2.coef i).num : R) * q.1.const.num)
/-- Twice the sum of an entry constraint over all slots of n places and lanes, as the Gram matrix gives it. -/
def ruleOnGram (rule : EntryRule) (slots width w : ℕ) (n : R) (G : ℕ → ℕ → R) : R := (rule.map fun q =>
  ∑ slot ∈ range slots, ∑ i ∈ range w, ∑ j ∈ range w, cell q i j * G (width * slot + i) (width * slot + j) +
    2 * n * slots * ((q.1.const.num : R) * q.2.const.num)).sum
end
/-- **The function's debt**: on bits that meet the earlier constraints, each is of one sign and not large. -/
def Signed (rules : List EntryRule) (w entries : ℕ) : Prop := ∀ i, ∀ rule ∈ rules[i]?, ∃ s : ℤ, s ^ 2 = 1 ∧ ∀ x : ℕ → ℤ,
  (∀ j, x j = 0 ∨ x j = 1) → (∀ r ∈ rules.take i, ruleAt r w x = 0) → 0 ≤ s * ruleAt rule w x ∧ entries * (s * ruleAt rule w x) ≤ 2 ^ 126
namespace Direct
variable {p : ℕ} [Big p] {L : Layout} {X Y : Wide (ZMod p)} {t : Slab}

theorem ruleAt_cast (rule : EntryRule) (w) (x : ℕ → ℤ) : ((ruleAt rule w x : ℤ) : ZMod p) = ruleAt rule w fun i => (x i : ZMod p) := by
  simp [ruleAt, Form.at, Int.cast_list_sum, List.map_map, Function.comp_def]
theorem ruleAt_congr {R} [CommRing R] (rule : EntryRule) {w} {x y : ℕ → R} (h : ∀ i < w, x i = y i) : ruleAt rule w x = ruleAt rule w y := by
  have (f : Form) : f.at w x = f.at w y := congrArg (· + _) (sum_congr rfl fun i m => by rw [h i (mem_range.1 m)])
  simp only [ruleAt, this]
theorem nat_zero {ι} {s : Finset ι} {n : ι → ℕ} (small : ∑ i ∈ s, n i < 2 ^ 127) (h : ∑ i ∈ s, (n i : ZMod p) = 0) : ∀ i ∈ s, n i = 0 := by
  rw [← Nat.cast_sum, ZMod.natCast_eq_zero_iff] at h
  exact sum_eq_zero_iff.1 (Nat.eq_zero_of_dvd_of_lt h (small.trans ((Nat.le_add_right _ 2).trans_lt Big.low)))

/-- The entries of one row of a table: card of a side, lane, side, j1, j2, a. -/
def Layout.spots (L : Layout) (t : Slab) : Finset ((ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) :=
  (range L.half ×ˢ range 32) ×ˢ range L.sides ×ˢ range t.J1 ×ˢ range t.J2 ×ˢ range t.A
def spot (X : Wide (ZMod p)) (t : Slab) (q : (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) (row : ℕ) : ZMod p :=
  X q.1.1 row q.1.2 q.2.1 (t.number q.2.2.1 q.2.2.2.1 q.2.2.2.2)
theorem gram_eq (i j) : L.gram X t i j = ∑ q ∈ L.spots t, spot X t q i * spot X t q j := by
  simp only [Layout.gram, Layout.adds, Layout.places, Layout.spots, sum_product, spot, Pi.mul_apply]
theorem totals_spots (i) : L.totals X t i = ∑ q ∈ L.spots t, spot X t q i := by
  simp only [Layout.totals, Layout.adds, Layout.places, Layout.spots, sum_product, spot]
theorem card_spots : #(L.spots t) = 32 * L.cards * t.A * (t.J1 * t.J2) := by simp [Layout.spots, Layout.cards]; ring
/-- P holds of all places and lanes of t, as functions of the row. -/
def Layout.Columns (L : Layout) (X : Wide (ZMod p)) (t : Slab) (P : (ℕ → ZMod p) → Prop) : Prop :=
  ∀ j1 < t.J1, ∀ j2 < t.J2, ∀ a < t.A, ∀ card < L.cards, ∀ lane < 32, P (L.part X t card j1 a j2 · lane)
theorem columns_iff {P} : L.Columns X t P ↔ ∀ q ∈ L.spots t, P (spot X t q) := by
  have pos : 0 < L.half := Nat.two_pow_pos _
  constructor
  · rintro h ⟨⟨k, lane⟩, s, j1, j2, a⟩ m
    simp only [Layout.spots, mem_product, mem_range] at m
    have := h j1 m.2.2.1 j2 m.2.2.2.1 a m.2.2.2.2 (L.half * s + k) (by unfold Layout.cards; nlinarith [m.1.1, m.2.1]) lane m.1.2
    simpa only [Layout.part, Nat.mul_add_mod, Nat.mod_eq_of_lt m.1.1, Nat.mul_add_div pos, Nat.div_eq_of_lt m.1.1, Nat.add_zero] using! this
  · intro h j1 a1 j2 a2 a a3 card a4 lane a5
    exact h ((card % L.half, lane), card / L.half, j1, j2, a) (by
      simp only [Layout.spots, mem_product, mem_range]
      exact ⟨⟨Nat.mod_lt _ pos, a5⟩, Nat.div_lt_of_lt_mul (mul_comm L.half _ ▸ a4), a1, a2, a3⟩)
theorem entries_iff {P} : L.Entries X P ↔ ∀ t ∈ L.tables, L.Columns X t fun x => ∀ row < t.rows, P (x row) :=
  ⟨fun h t m j1 a j2 b x c card d lane e row f => h t j1 j2 x ⟨m, a, b, c⟩ card d row f lane e,
    fun h t j1 j2 x m card d row f lane e => h t m.1 j1 m.2.1 j2 m.2.2.1 x m.2.2.2 card d lane e row f⟩
theorem Slab.under_blocks (t : Slab) : t.A ≤ t.blocks * 512 := by unfold Slab.blocks ceilDiv; omega
theorem digit_inj {n a b c d : ℕ} (h : b < n) (h' : d < n) (e : a * n + b = c * n + d) : a = c ∧ b = d := by
  have := congrArg (· % n) e
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at this
  subst this; exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel e), rfl⟩

/-- **Bits.** -/
theorem bits_of_totals {e R : ℕ} (ok : L.Ok) (close : L.Close e X Y) (ref : L.Entries Y Bit) (small : L.Entries X (Small R))
    (diag : ∀ t ∈ L.tables, ∀ i < t.rows, L.totals X t i = L.gram X t i i) (few : e * (L.half * 32 * (R * R + R)) < 2 ^ 127) :
    L.Entries X Bit := by
  obtain ⟨B, hB, same⟩ := close
  refine entries_iff.2 fun t m => columns_iff.2 fun q₀ m₀ row lt => ?_
  let key (q : (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) := (q.2.1, t.number q.2.2.1 q.2.2.2.1 q.2.2.2.2)
  have each q (mq : q ∈ L.spots t) : ∃ n : ℕ, spot X t q row * spot X t q row - spot X t q row = n ∧ n ≤ if key q ∈ B then R * R + R else 0 := by
    split_ifs with h
    · obtain ⟨n, h3, h4, h5⟩ := columns_iff.1 (entries_iff.1 small t m) q mq row lt
      obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n * n - n by nlinarith [Int.le_self_sq n])
      exact ⟨u, by rw [h5]; exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hu, by zify; nlinarith⟩
    · have b := columns_iff.1 (entries_iff.1 ref t m) q mq row lt
      simp only [Layout.spots, mem_product, mem_range] at mq
      obtain ⟨-, a, c, -⟩ := ok.each t m
      have : t.number q.2.2.1 q.2.2.2.1 q.2.2.2.2 < L.numbers := by
        have u : q.2.2.1 * t.J2 + q.2.2.2.1 + 1 ≤ t.J1 * t.J2 := by nlinarith [mq.2.2.1, mq.2.2.2.1]
        have v := Nat.mul_le_mul_right (t.blocks * 512) u
        replace a := a.trans ok.room; have := t.under_blocks; have := mq.2.2.2.2
        unfold Slab.number; unfold Slab.span at a; rw [Nat.add_mul _ 1] at v; simp only [← mul_assoc] at v; omega
      rw [show spot X t q row = spot Y t q row from same _ mq.2.1 _ this h _ mq.1.1 _ (lt.trans_le c) _ mq.1.2]
      rcases b with b | b <;> exact ⟨0, by rw [b]; simp, le_rfl⟩
  choose! n hn using each
  have zero := nat_zero (p := p) (s := L.spots t) (n := n) (lt_of_le_of_lt ?_ few) (by
    rw [← sum_congr rfl fun q mq => (hn q mq).1, sum_sub_distrib, ← gram_eq, ← totals_spots, diag t m row lt, sub_self]) q₀ m₀
  · have := (hn q₀ m₀).1
    rw [zero, Nat.cast_zero, ← mul_sub_one, mul_eq_zero, sub_eq_zero] at this; exact this
  · refine (sum_le_sum fun q mq => (hn q mq).2).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((card_le_card_of_injOn (t := B ×ˢ range L.half ×ˢ range 32) (fun q => (key q, q.1)) (fun q mq => ?_) fun q mq r mr e => ?_).trans ?_)
    · simp only [coe_filter, Layout.spots, mem_product, Set.mem_ofPred_eq] at mq
      exact mem_coe.2 (mem_product.2 ⟨mq.2, mem_product.2 mq.1.1⟩)
    · simp only [coe_filter, Layout.spots, mem_product, Set.mem_ofPred_eq, mem_range] at mq mr
      simp only [key, Prod.mk.injEq, Slab.number, add_assoc, add_right_inj, mul_assoc] at e
      obtain ⟨a, b⟩ := digit_inj (mq.1.2.2.2.2.trans_le t.under_blocks) (mr.1.2.2.2.2.trans_le t.under_blocks) e.1.2
      obtain ⟨c, d⟩ := digit_inj mq.1.2.2.2.1 mr.1.2.2.2.1 a
      exact Prod.ext e.2 (Prod.ext e.1.1 (Prod.ext c (Prod.ext d b)))
    · simpa using Nat.mul_le_mul_right _ hB
theorem Bit.sq {x : ZMod p} (h : Bit x) : x * x = x := by rcases h with h | h <;> simp [h]
theorem totals_of_bits {i} (h : L.Columns X t (Bit <| · i)) : L.totals X t i = L.gram X t i i := by
  rw [gram_eq, totals_spots]; exact sum_congr rfl fun q m => (columns_iff.1 h q m).sq.symm

theorem cell_sum (q : Form × Form) {w} {x : ℕ → ZMod p} (h : ∀ i < w, Bit (x i)) :
    ∑ i ∈ range w, ∑ j ∈ range w, cell q i j * (x i * x j) + 2 * ((q.1.const.num : ZMod p) * q.2.const.num) = 2 * (q.1.at w x * q.2.at w x) := by
  have (i) (m : i ∈ range w) (c : ZMod p) : ∑ j ∈ range w, 2 * (if i = j then 1 else 0) * c * (x i * x j) = 2 * (c * x i) := by
    rw [sum_eq_single_of_mem i m fun j _ ne => by simp [ne.symm], if_pos rfl, (h i (mem_range.1 m)).sq]; ring
  have cross (f g : ℕ → ZMod p) : ∑ i ∈ range w, ∑ j ∈ range w, f i * g j * (x i * x j) = (∑ i ∈ range w, f i * x i) * ∑ j ∈ range w, g j * x j := by
    rw [sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [cell, Form.at]
  rw [sum_congr rfl fun i m => by simp only [add_mul (_ + _), sum_add_distrib]; rw [this i m]]
  have lin (f : ℕ → ZMod p) (c) : ∑ i ∈ range w, f i * c * x i = (∑ i ∈ range w, f i * x i) * c := by
    rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  simp only [add_mul, sum_add_distrib, cross, ← mul_sum _ _ (2 : ZMod p), lin]
  ring
section
variable {ι : Type} {S : Finset ι} {v : ι → ℕ → ZMod p}
/-- For bits, the Gram matrix gives twice the constraint's sum. -/
theorem ruleOnGram_eq (rule : EntryRule) {slots width w} (bits : ∀ q ∈ S, ∀ slot < slots, ∀ i < w, Bit (v q (width * slot + i))) :
    ruleOnGram rule slots width w (#S : ZMod p) (∑ q ∈ S, v q · * v q ·) =
      2 * ∑ y ∈ S ×ˢ range slots, ruleAt rule w fun i => v y.1 (width * y.2 + i) := by
  unfold ruleOnGram ruleAt
  induction rule with
  | nil => simp
  | cons q rule ih =>
    simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib, mul_add]
    congr 1
    rw [mul_sum, ← sum_congr rfl fun y m => cell_sum q (x := fun i => v y.1 (width * y.2 + i))
      (bits _ (mem_product.1 m).1 _ (mem_range.1 (mem_product.1 m).2)), sum_add_distrib, sum_product_right]
    congr 1
    · refine sum_congr rfl fun s _ => ?_
      simp only [mul_sum]
      rw [sum_comm (s := S)]; exact sum_congr rfl fun _ _ => sum_comm
    · simp; ring

/-- What entryConstraints batches in, of a Gram matrix G over n places and lanes. -/
structure OnGram {R} [CommRing R] (rules : List EntryRule) (slots width zeros rows : ℕ) (n : R) (G : ℕ → ℕ → R) : Prop where
  unused : ∀ i < rows, slots * width ≤ i → G i i = 0
  planes : ∀ i < zeros, ∑ slot ∈ range slots, G (width * slot + (width - zeros + i)) (width * slot + (width - zeros + i)) = 0
  rules : ∀ rule ∈ rules, ruleOnGram rule slots width (width - zeros) n G = 0
/-- What that says of one place and lane. -/
structure Obeys {R} [CommRing R] (rules : List EntryRule) (slots width zeros rows : ℕ) (x : ℕ → R) : Prop where
  unused : ∀ i < rows, slots * width ≤ i → x i = 0
  planes : ∀ slot < slots, ∀ i < zeros, x (width * slot + (width - zeros + i)) = 0
  rules : ∀ slot < slots, ∀ rule ∈ rules, ruleAt rule (width - zeros) (fun i => x (width * slot + i)) = 0
variable {rules : List EntryRule} {slots width zeros : ℕ}
theorem row_lt {slot i rows} (fit : slots * width ≤ rows) (a : slot < slots) (b : i < width) : width * slot + i < rows := by nlinarith
theorem bits_zero {ι} {s : Finset ι} {x : ι → ZMod p} (few : #s < 2 ^ 127) (bits : ∀ i ∈ s, Bit (x i)) (h : ∑ i ∈ s, x i * x i = 0) : ∀ i ∈ s, x i = 0 := by
  have e i (m : i ∈ s) : x i * x i = ((if x i = 0 then 0 else 1 : ℕ) : ZMod p) := by rcases bits i m with b | b <;> simp [b]
  intro i m
  have := nat_zero (p := p) (lt_of_le_of_lt ((sum_le_card_nsmul _ _ 1 fun _ _ => by split <;> simp).trans_eq (by simp)) few) ((sum_congr rfl e).symm.trans h) i m
  simpa using this
/-- **Entry constraints**, for bits. -/
theorem keeps_iff {rows} (bit : ∀ q ∈ S, ∀ row < rows, Bit (v q row)) (fit : slots * width ≤ rows) (z : zeros ≤ width)
    (signed : Signed rules (width - zeros) (#S * slots)) (few : #S * (slots + 1) < 2 ^ 47) :
    OnGram rules slots width zeros rows (#S : ZMod p) (∑ q ∈ S, v q · * v q ·) ↔ ∀ q ∈ S, Obeys rules slots width zeros rows (v q) := by
  have twice rule := ruleOnGram_eq rule (slots := slots) (width := width) (w := width - zeros) fun q m slot a i b => bit q m _ (row_lt fit a (by omega))
  have many : #(S ×ˢ range slots) + #S < 2 ^ 47 := by simpa [mul_add] using few
  refine ⟨fun h => ?_, fun h => ⟨fun i a b => ?_, fun i a => sum_eq_zero fun s b => ?_, fun r m => ?_⟩⟩
  · let x (y : _ × ℕ) (i : ℕ) : ℤ := if v y.1 (width * y.2 + i) = 0 then 0 else 1
    have cast r y (m : y ∈ S ×ˢ range slots) : ((ruleAt r (width - zeros) (x y) : ℤ) : ZMod p) = ruleAt r (width - zeros) fun i => v y.1 (width * y.2 + i) := by
      rw [ruleAt_cast]
      refine ruleAt_congr _ fun i b => ?_
      rcases bit _ (mem_product.1 m).1 _ (row_lt fit (mem_range.1 (mem_product.1 m).2) (show i < width by omega)) with c | c <;> simp [x, c]
    have all n : ∀ y ∈ S ×ˢ range slots, ∀ r ∈ rules.take n, ruleAt r (width - zeros) (x y) = 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro y m r a
        rw [List.take_add_one, List.mem_append] at a
        refine a.elim (ih y m r) fun a => ?_
        obtain ⟨s, one, pos⟩ := signed n r (Option.mem_toList.1 a)
        replace pos y m := pos (x y) (fun j => by unfold x; split <;> simp) (ih y m)
        have := nat_zero (p := p) (s := S ×ˢ range slots) (n := fun y => (s * ruleAt r (width - zeros) (x y)).toNat)
          ((sum_le_card_nsmul _ _ (2 ^ 126 / #(S ×ˢ range slots)) fun y m => by
            rw [Nat.le_div_iff_mul_le (card_pos.2 ⟨y, m⟩), mul_comm, card_product, card_range]; zify; rw [Int.toNat_of_nonneg (pos y m).1]
            exact_mod_cast (pos y m).2).trans_lt ((Nat.mul_div_le ..).trans_lt (by norm_num))) (by
            have two : (2 : ZMod p) ≠ 0 := fun e => by
              have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e)); have := Big.low (p := p); omega
            rw [sum_congr rfl fun y m => by rw [← Int.cast_natCast, Int.toNat_of_nonneg (pos y m).1, Int.cast_mul, cast r y m], ← mul_sum,
              (mul_eq_zero.1 ((twice r).symm.trans (h.rules r (List.mem_of_getElem? (Option.mem_toList.1 a))))).resolve_left two, mul_zero]) y m
        have : s * ruleAt r (width - zeros) (x y) = 0 := by have := pos y m; omega
        exact (mul_eq_zero.1 this).resolve_left fun e => by simp [e] at one
    refine fun q m => ⟨fun i a b => ?_, fun s a i b => ?_, fun s a r b => ?_⟩
    · exact bits_zero (by omega) (fun q m => bit q m i a) (h.unused i a b) q m
    · refine bits_zero (s := S ×ˢ range slots) (x := fun y => v y.1 (width * y.2 + (width - zeros + i))) (by omega)
        (fun y m => bit _ (mem_product.1 m).1 _ (row_lt fit (mem_range.1 (mem_product.1 m).2) (by omega))) ?_ (q, s) (mem_product.2 ⟨m, mem_range.2 a⟩)
      simpa only [sum_product_right] using h.planes i b
    · have m' := mem_product.2 (show (q, s).1 ∈ _ ∧ (q, s).2 ∈ _ from ⟨m, mem_range.2 a⟩)
      rw [← cast r _ m', all rules.length _ m' r (by simpa using b), Int.cast_zero]
  · exact sum_eq_zero fun q m => by rw [(h q m).unused i a b, mul_zero]
  · exact sum_eq_zero fun q m => by rw [(h q m).planes s (mem_range.1 b) i a, mul_zero]
  · rw [twice, sum_eq_zero fun y a => (h _ (mem_product.1 a).1).rules _ (mem_range.1 (mem_product.1 a).2) r m, mul_zero]
end

/-! ## The two terms that step 5 leaves -/
theorem sum_list {ι α} (s : Finset ι) (l : List α) (f : ι → α → ZMod p) : ∑ i ∈ s, (l.map (f i)).sum = (l.map fun y => ∑ i ∈ s, f i y).sum := by
  induction l <;> simp_all [sum_add_distrib]
theorem sum_spots (g : ℕ → ℕ → Row (ZMod p)) : ∑ card ∈ range L.half, ∑ lane ∈ range 32, L.adds t (g card lane) =
    ∑ q ∈ L.spots t, spot (fun card _ => g card) t q 0 := totals_spots (X := fun card _ => g card) 0
theorem Q_eq (all a b) : L.Q all X a b =
    (all.map fun y => y.onSquares * ∑ i ∈ range L.rows, ∑ j ∈ range L.rows, a i * b j * L.gram X y.t i j).sum := by
  simp only [Layout.Q, Layout.squares, sum_list, ← mul_sum, sum_spots]
  refine congrArg _ (List.map_congr_left fun y _ => congrArg _ ?_)
  simp only [gram_eq, mul_sum, sum_comm (t := L.spots y.t)]
  refine sum_congr rfl fun q _ => ?_
  simp only [spot, Layout.onRows, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem sum_cards (f : ℕ → ZMod p) (n : ℕ) : ∀ s, ∑ c ∈ range (s * n), f c = ∑ side ∈ range s, ∑ k ∈ range n, f (n * side + k)
  | 0 => by simp
  | s + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_succ, sum_cards f n s, mul_comm]
theorem l_eq (all a) : L.l all X a = (all.map fun y => y.onTotals * ∑ i ∈ range L.rows, a i * L.totals X y.t i +
    ∑ card ∈ range L.cards, ∑ j1 ∈ range y.t.J1, ∑ j2 ∈ range y.t.J2, ∑ i ∈ range L.rows,
      y.onChunk card j1 j2 * a i * L.values X y.t y.w card j1 j2 i).sum := by
  simp only [Layout.l, Layout.linear, sum_list, sum_add_distrib, ← mul_sum, sum_spots]
  refine congrArg _ (List.map_congr_left fun y _ => congrArg₂ _ (congrArg _ ?_) ?_)
  · simp only [totals_spots, mul_sum, sum_comm (t := L.spots y.t)]
    exact sum_congr rfl fun q _ => by simp only [spot, Layout.onRows, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rw [Layout.cards, sum_cards, sum_comm (s := range L.sides)]
    refine sum_congr rfl fun k m => ?_
    simp only [Layout.places, Layout.values, Layout.part, Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 m), Nat.add_zero,
      Nat.mul_add_div (show 0 < L.half from Nat.two_pow_pos _), Nat.div_eq_of_lt (mem_range.1 m),
      Layout.onRows, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    iterate 3 rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm, sum_comm (s := range L.rows)]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Direct
end Readable
