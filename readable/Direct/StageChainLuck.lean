-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The chain's sums on plain values, and that they can't all be small if an entry is large. -/
import Direct.Slab
import KL.ShortTap
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct
open Finset KL Function
variable {F : Type} [Field F]

/-! ## Levels of subset sums -/
structure Levels (F : Type) where
  (lanes : ℕ → ℕ) (over' : ℕ → Finset (ℕ × ℕ)) (bit : (t g k : ℕ) → ℕ × ℕ → ℕ) (inner : ℕ → BitPool → (g k : ℕ) → ℕ × ℕ → F)
  (own : (t k : ℕ) → ℕ × ℕ) (rank : (g t k : ℕ) → ℕ) (reach : ℕ → ℤ)
namespace Levels
variable (V : Levels F)
def val (t : ℕ) (X : BitPool) (g k' k : ℕ) : F := ∑ i ∈ V.over' t, bitF X (t, V.bit t g k i) * V.inner t X g k' i
def pick (X : BitPool) (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if h : ∃ k < V.lanes t, ¬ Small (V.reach (t + 1)) (V.val t X g (pick X g t) k) then h.choose else 0
theorem small_sub {R : ℤ} {x y : F} : Small R x → Small R y → Small (2 * R) (x - y)
  | ⟨a, _, _, ha⟩, ⟨b, _, _, hb⟩ => ⟨a - b, by omega, by omega, by rw [ha, hb, Int.cast_sub]⟩
theorem catches {counts : List ℕ} {n G : ℕ} (before : ℕ → ℕ) (first : before 0 = 1) (next : ∀ t, before (t + 1) = V.lanes t) (pos : ∀ t, 0 < V.lanes t)
    (low : ∀ t X u a, t ≤ u → V.inner t (flipAt X (u, a)) = V.inner t X)
    (mem : ∀ t < n, ∀ k < before t, V.own t k ∈ V.over' t)
    (link : ∀ t, t + 1 < n → ∀ X g k' k, V.inner (t + 1) X g k (V.own (t + 1) k) = V.val t X g k' k)
    (half : ∀ t < n, V.reach t = 2 * V.reach (t + 1))
    (inside : ∀ t < n, ∀ g < G, ∀ k < V.lanes t, ∀ i ∈ V.over' t, V.bit t g k i < 256 * counts.getD t 0)
    (apart : ∀ t < n, ∀ g < G, ∀ k < V.lanes t, ∀ g' < G, ∀ k' < V.lanes t, ∀ i ∈ V.over' t, ∀ j < before t,
      V.bit t g' k' i = V.bit t g k (V.own t j) → if (g', k') = (g, k) then i = V.own t j else V.rank g' t k' < V.rank g t k)
    (big : ∀ X g, ¬ Small (V.reach 0) (V.inner 0 X g 0 (V.own 0 0))) (n0 : 0 < n) :
    Pr counts (fun raw => ∀ g < G, ∀ k' < before (n - 1), ∀ k < V.lanes (n - 1), Small (V.reach n) (V.val (n - 1) (tossBits raw) g k' k)) ≤
      up ((∑ t ∈ range n, 1 / 2 ^ V.lanes t) ^ G) := by
  have lt X g : ∀ t, V.pick X g t < before t
    | 0 => first ▸ Nat.one_pos
    | t + 1 => by rw [pick, next]; split_ifs with h; exacts [h.choose_spec.1, pos t]
  have valLow t X u a (h : t < u) : V.val t (flipAt X (u, a)) = V.val t X := by
    funext g k' k; simp only [val, low t X u a h.le]
    exact sum_congr rfl fun i _ => by rw [bitF, bitF, flipAt, update_of_ne (by simp [h.ne])]
  have pickLow X u a g : ∀ t ≤ u, V.pick (flipAt X (u, a)) g t = V.pick X g t := fun t => t.rec (fun _ => rfl) fun t ih h => by
    simp only [pick, valLow t X u a h, ih (by omega)]
  let D (g : Fin G) t k X := ¬ Small (V.reach t) (V.inner t X g (V.pick X g t) (V.own t (V.pick X g t))) ∧ Small (V.reach (t + 1)) (V.val t X g (V.pick X g t) k)
  have diff t X a g k' k : V.val t (flipAt X (t, a)) g k' k - V.val t X g k' k =
      ∑ i ∈ V.over' t, if V.bit t g k i = a then (bitF (flipAt X (t, a)) (t, a) - bitF X (t, a)) * V.inner t X g k' i else 0 := by
    simp only [val, low t X t a le_rfl, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split
    · next h => rw [h, sub_mul]
    · next h => rw [bitF, bitF, flipAt, update_of_ne (by simp [h]), sub_self]
  refine (Pr_mono fun raw h g => ?_).trans ((Pr_levels (n := n) (ρ := ℕᵒᵈ) (fun t => range (V.lanes t)) (fun (g : Fin G) t k => OrderDual.toDual (V.rank g t k)) D
    (fun g t k X => (t, V.bit t g k (V.own t (V.pick X g t)))) (fun g t ht k hk X => ?_) fun g t ht k hk g' t' le k' hk' ne r X d => ?_).trans_eq (by simp))
  · by_contra! no
    have live : ∀ t < n, ¬ Small (V.reach t) (V.inner t (tossBits raw) g (V.pick (tossBits raw) g t) (V.own t (V.pick (tossBits raw) g t))) :=
      fun t => t.rec (fun _ => big _ _) fun t ih ht => by
        obtain ⟨k, hk, d⟩ := no t (by omega)
        have e : ∃ k < V.lanes t, ¬ Small (V.reach (t + 1)) (V.val t (tossBits raw) g (V.pick (tossBits raw) g t) k) :=
          ⟨k, mem_range.1 hk, fun s => d ⟨ih (by omega), s⟩⟩
        rw [link t ht _ _ (V.pick (tossBits raw) g t), pick, dif_pos e]; exact e.choose_spec.2
    obtain ⟨k, hk, d⟩ := no (n - 1) (by omega)
    exact d ⟨live _ (by omega), by rw [Nat.sub_add_cancel n0]; exact h g g.2 _ (lt ..) k (mem_range.1 hk)⟩
  · have m := mem t ht _ (lt X g t)
    refine ⟨inside t ht g g.2 k (mem_range.1 hk) _ m, by simp only [pickLow X t _ g t le_rfl], fun d d' => d.1 ?_⟩
    have b := d'.2
    rw [pickLow X t _ g t le_rfl] at b
    have q := diff t X (V.bit t g k (V.own t (V.pick X g t))) g (V.pick X g t) k
    rw [sum_eq_single_of_mem _ m fun i hi ne => if_neg fun e => ne (by simpa using apart t ht g g.2 k (mem_range.1 hk) g g.2 k (mem_range.1 hk) i hi _ (lt X g t) e), if_pos rfl] at q
    rw [half t ht]
    simp only [bitF, flipAt, update_self] at q
    cases hx : X (t, V.bit t g k (V.own t (V.pick X g t))) <;> simp only [hx] at q
    · have := small_sub b d.2; simp only [flipAt, hx] at this; rw [q] at this; simpa using this
    · have := small_sub d.2 b; simp only [flipAt, hx] at this; rw [← neg_sub, q] at this; simpa using this
  · simp only [D, pickLow X t _ g' t' le, low t' X t _ le]
    refine ⟨d.1, ?_⟩
    rcases le.lt_or_eq with h | rfl
    · rw [valLow t' X t _ h]; exact d.2
    · rw [sub_eq_zero.1 ((diff ..).trans (sum_eq_zero fun i hi => if_neg fun e => ?_))]; · exact d.2
      have := apart t' ht g g.2 k (mem_range.1 hk) g' g'.2 k' (mem_range.1 hk') i hi _ (lt X g t') e
      rw [if_neg fun e => ne (by simpa [Fin.ext_iff] using e)] at this
      exact absurd (r rfl) (not_le.2 this)
end Levels

/-! ## Windows -/
/-- The number whose ternary digits are the sums of the bits of k and j. -/
def win : (n k j : ℕ) → ℕ | 0, _, _ => 0 | n + 1, k, j => 3 * win n (k / 2) (j / 2) + (k % 2 + j % 2)
def unlike : (n k j : ℕ) → ℕ | 0, _, _ => 0 | n + 1, k, j => unlike n (k / 2) (j / 2) + (k + j) % 2
theorem win_lt : ∀ n k j, win n k j < 3 ^ n
  | 0, _, _ => Nat.one_pos
  | n + 1, k, j => by have := win_lt n (k / 2) (j / 2); rw [win, pow_succ]; omega
theorem win_eq : ∀ {n k j k' j'}, k < 2 ^ n → j < 2 ^ n → k' < 2 ^ n → j' < 2 ^ n → win n k' j' = win n k j →
    k' = k ∧ j' = j ∨ k' ≠ k ∧ unlike n k' j < unlike n k j
  | 0, _, _, _, _ => by omega
  | n + 1, k, j, k', j' => fun a b c d e => by
    rw [pow_succ] at a b c d; rw [win, win] at e; rw [unlike, unlike]
    rcases win_eq (n := n) (k := k / 2) (j := j / 2) (k' := k' / 2) (j' := j' / 2) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨x, y⟩ | ⟨x, y⟩
    all_goals
      replace e : k' % 2 + j' % 2 = k % 2 + j % 2 := by omega
      clear a b c d
      rcases k.mod_two_eq_zero_or_one with _ | _ <;> rcases k'.mod_two_eq_zero_or_one with _ | _ <;> (try rw [x]) <;> omega

/-- The chain's bits by their numbers, and its sizes. -/
structure Sifting (F : Type) where
  (B1 B2 B3 B4 : ℕ → F) (cards periods rows chunks : ℕ)
def stride (n : ℕ) : ℕ := roundUp (n / 64) 8
def windowAt (s g k h j : ℕ) : ℕ := s * (729 * (k / 4) + win 6 (4 * g + k % 4) j) + h
namespace Sifting
variable (x : Sifting F)
def at1 (g k a lane : ℕ) : ℕ := 512 * win 7 (8 * g + k) (32 * (a % 4) + lane) + a % 2048 / 4
def at2 (g k i k' : ℕ) : ℕ := 8 * (10 * (16 * i + g) + k) + k'
def at3 (g k k' row : ℕ) : ℕ := windowAt (stride (10 * x.rows)) g k (x.rows / 64 * k' + row / 64) (row % 64)
def at4 (g k card chunk : ℕ) : ℕ :=
  windowAt (stride (x.chunks * x.cards)) g k (chunk / (64 / x.cards)) (x.cards * (chunk % (64 / x.cards)) + card)
variable (y : (card chunk row a lane : ℕ) → F)
def S1 (g k i card chunk row : ℕ) : F := ∑ a ∈ range 2048, ∑ lane ∈ range 32, x.B1 (at1 g k a lane) * y card chunk row (2048 * i + a) lane
def S2 (g k card chunk row : ℕ) : F := ∑ i ∈ range x.periods, ∑ k' ∈ range 8, x.B2 (at2 g k i k') * x.S1 y g k' i card chunk row
def S3 (g k card chunk : ℕ) : F := ∑ k' ∈ range 10, ∑ row ∈ range x.rows, x.B3 (x.at3 g k k' row) * x.S2 y g k' card chunk row
def S4 (g k k' : ℕ) : F := ∑ card ∈ range x.cards, ∑ chunk ∈ range x.chunks, x.B4 (x.at4 g k card chunk) * x.S3 y g k' card chunk
structure Ok : Prop where
  cards : x.cards ∣ 64
  rows : 64 ∣ x.rows
  chunks : 64 / x.cards ∣ x.chunks
/-- The numbers of bits. -/
def sizes (cards periods rows chunks : ℕ) : List ℕ := [3 ^ 7 * 2048 / 4, 16 * 10 * 8 * periods, 3 ^ 7 * stride (10 * rows), 3 ^ 7 * stride (chunks * cards)]
def drawn (cards periods rows chunks : ℕ) (X : BitPool) : Sifting F :=
  ⟨fun i => bitF X (0, i), fun i => bitF X (1, i), fun i => bitF X (2, i), fun i => bitF X (3, i), cards, periods, rows, chunks⟩
def risk : ℚ≥0 := (1 / 2 ^ 8 + 1 / 2 ^ 10 + 1 / 2 ^ 12 + 1 / 2 ^ 12) ^ 16
theorem le_stride (n : ℕ) : n / 64 ≤ stride n := by unfold stride roundUp ceilDiv; omega
theorem at1_lt (g k a lane) : at1 g k a lane < 3 ^ 7 * 2048 / 4 := by
  have := win_lt 7 (8 * g + k) (32 * (a % 4) + lane); unfold at1; omega
theorem windowAt_lt {s g k h j : ℕ} (hk : k < 12) (hh : h < s) : windowAt s g k h j < 3 ^ 7 * s := by
  have := win_lt 6 (4 * g + k % 4) j
  have := Nat.mul_le_mul_left s (show 729 * (k / 4) + win 6 (4 * g + k % 4) j + 1 ≤ 3 ^ 7 by omega)
  unfold windowAt; rw [mul_add] at this; omega
theorem windowAt_eq {s g k h j g' k' h' j' : ℕ} (a : g < 16) (b : g' < 16) (hh : h < s) (hh' : h' < s) (c : j < 64) (d : j' < 64)
    (e : windowAt s g' k' h' j' = windowAt s g k h j) :
    if (g', k') = (g, k) then h' = h ∧ j' = j else unlike 6 (4 * g' + k' % 4) j < unlike 6 (4 * g + k % 4) j := by
  obtain ⟨u, v⟩ := (digit_eq hh' hh).1 e
  obtain ⟨u, w⟩ := (digit_eq (win_lt 6 ..) (win_lt 6 ..)).1 u
  have := win_eq (by omega) c (by omega) d w
  simp only [Prod.mk.injEq]; split <;> omega
variable {x} in
omit [Field F] in
theorem Ok.bounds (ok : x.Ok) : (∀ k < 10, ∀ row < x.rows, x.rows / 64 * k + row / 64 < stride (10 * x.rows)) ∧
    ∀ card < x.cards, ∀ chunk < x.chunks, chunk / (64 / x.cards) < stride (x.chunks * x.cards) ∧ x.cards * (chunk % (64 / x.cards)) + card < 64 := by
  obtain ⟨⟨near, e⟩, ⟨r, hr⟩, m, hm⟩ := ok
  refine ⟨fun k hk row h => ?_, fun card hc chunk h => ?_⟩
  · have := le_stride (10 * x.rows); have := Nat.mul_le_mul_left (x.rows / 64) (show k ≤ 9 by omega); omega
  · have n : 64 / x.cards = near := Nat.div_eq_of_eq_mul_right (by omega) e
    have pos : 0 < near := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [n] at hm ⊢
    refine ⟨lt_of_lt_of_le ?_ (le_stride _), ?_⟩
    · rw [show x.chunks * x.cards = 64 * m by rw [hm, e]; ring, Nat.mul_div_cancel_left _ (by omega)]
      exact Nat.div_lt_of_lt_mul (hm ▸ h)
    · have := Nat.mul_le_mul_left x.cards (show chunk % near + 1 ≤ near from Nat.mod_lt _ pos); rw [mul_add] at this; omega

/-- **The chain's luck.** -/
theorem catches {cards periods rows chunks : ℕ} (ok : (drawn (F := F) cards periods rows chunks 0).Ok) (R : ℤ) :
    Pr ((sizes cards periods rows chunks).map (ceilDiv · 256)) (fun raw =>
      (∀ g < 16, ∀ k < 12, ∀ k' < 12, Small R ((drawn cards periods rows chunks (tossBits raw)).S4 y g k k')) ∧
      ¬ ∀ card < cards, ∀ chunk < chunks, ∀ row < rows, ∀ a < 2048 * periods, ∀ lane < 32, Small (16 * R) (y card chunk row a lane)) ≤ up risk := by
  refine Pr_unless fun no => ?_
  push Not at no
  obtain ⟨card, hc, chunk, hh, row, hr, a, ha, lane, hl, big⟩ := no
  let z := drawn (F := F) cards periods rows chunks
  let V : Levels F :=
    { lanes | 0 => 8 | 1 => 10 | _ => 12
      over' | 0 => range 2048 ×ˢ range 32 | 1 => range periods ×ˢ range 8 | 2 => range 10 ×ˢ range rows | _ => range cards ×ˢ range chunks
      bit | 0, g, k, i => at1 g k i.1 i.2 | 1, g, k, i => at2 g k i.1 i.2 | 2, g, k, i => (z 0).at3 g k i.1 i.2 | _, g, k, i => (z 0).at4 g k i.1 i.2
      inner | 0, _, _, _, i => y card chunk row (2048 * (a / 2048) + i.1) i.2 | 1, X, g, _, i => (z X).S1 y g i.2 i.1 card chunk row
            | 2, X, g, _, i => (z X).S2 y g i.1 card chunk i.2 | _, X, g, k, i => (z X).S3 y g k i.1 i.2
      own | 0, _ => (a % 2048, lane) | 1, k => (a / 2048, k) | 2, k => (k, row) | _, _ => (card, chunk)
      rank | g, 0, k => unlike 7 (8 * g + k) (32 * (a % 2048 % 4) + lane) | _, 1, _ => 0 | g, 2, k => unlike 6 (4 * g + k % 4) (row % 64)
           | g, _, k => unlike 6 (4 * g + k % 4) (cards * (chunk % (64 / cards)) + card)
      reach t := 2 ^ (4 - t) * R }
  have up' n : n ≤ 256 * ceilDiv n 256 := by unfold ceilDiv; omega
  obtain ⟨b3, b4⟩ := ok.bounds
  have keep X u b (t) (h : t < u) i : bitF (F := F) (flipAt X (u, b)) (t, i) = bitF X (t, i) := by
    rw [bitF, bitF, flipAt, update_of_ne (by simp [h.ne])]
  refine (Pr_mono fun raw h g hg k' hk' k hk => ?_).trans ((V.catches (n := 4) (G := 16) (fun | 0 => 1 | t + 1 => V.lanes t) rfl (fun _ => rfl)
    (fun | 0 | 1 | _ + 2 => Nat.succ_pos _) (fun t X u b le => ?_) (fun t ht k hk => ?_) (fun t ht X g k' k => ?_) (fun t ht => ?_) (fun t ht g hg k hk i hi => ?_)
    (fun t ht g hg k hk g' hg' k' hk' i hi j hj e => ?_) (fun X g => ?_) (by omega)).trans_eq ?_)
  · have := h g hg k hk k' hk'
    show Small (2 ^ 0 * R) (∑ i ∈ range cards ×ˢ range chunks, _)
    rw [sum_product, pow_zero, one_mul]; exact this
  · funext g k i
    rcases t with _ | _ | _ | t
    · rfl
    · simp only [V, z, drawn, S1, keep X u b 0 (by omega)]
    · simp only [V, z, drawn, S1, S2, keep X u b 0 (by omega), keep X u b 1 (by omega)]
    · simp only [V, z, drawn, S1, S2, S3, at3, keep X u b 0 (by omega), keep X u b 1 (by omega), keep X u b 2 (by omega)]
  · interval_cases t <;> simp only [V, mem_product, mem_range] at hk ⊢ <;> omega
  · have : t < 3 := by omega
    interval_cases t <;> simp only [Levels.val, V, sum_product] <;> rfl
  · interval_cases t <;> simp only [V] <;> ring
  · rw [show (0 : ℕ) = ceilDiv 0 256 from rfl, List.getD_map (f := (ceilDiv · 256))]
    refine lt_of_lt_of_le ?_ (up' _)
    interval_cases t <;> simp only [V, mem_product, mem_range, sizes, List.getD_cons_succ, List.getD_cons_zero] at hk hi ⊢
    · exact at1_lt ..
    · unfold at2; omega
    · exact windowAt_lt hk (b3 _ hi.1 _ hi.2)
    · exact windowAt_lt hk (b4 _ hi.1 _ hi.2).1
  · interval_cases t <;> simp only [V, mem_product, mem_range, Prod.ext_iff] at hk hk' hi hj e ⊢
    · obtain ⟨u, v⟩ := (digit_eq (by omega) (by omega)).1 e
      have := win_eq (by omega) (by omega) (by omega) (by omega) u
      split <;> omega
    · unfold at2 at e; split <;> omega
    · have := windowAt_eq hg hg' (b3 _ hj _ hr) (b3 _ hi.1 _ hi.2) (by omega) (by omega) e
      simp only [Prod.ext_iff] at this
      split_ifs at this ⊢; swap; · exact this
      obtain ⟨r, hr'⟩ := ok.rows
      have := (digit_eq (show i.2 / 64 < rows / 64 by simp only [drawn] at hr'; omega) (show row / 64 < rows / 64 by simp only [drawn] at hr'; omega)).1 this.1
      omega
    · have := windowAt_eq hg hg' (b4 _ hc _ hh).1 (b4 _ hi.1 _ hi.2).1 (b4 _ hc _ hh).2 (b4 _ hi.1 _ hi.2).2 e
      simp only [Prod.ext_iff] at this
      split_ifs at this ⊢; swap; · exact this
      have q := (digit_eq hi.1 hc).1 this.2
      exact ⟨q.2, by rw [← Nat.div_add_mod i.2 (64 / cards), ← Nat.div_add_mod chunk (64 / cards)]; exact congrArg₂ (fun a b => _ * a + b) this.1 q.1⟩
  · simp only [V, Nat.div_add_mod]; simpa using! big
  · simp [V, risk, sum_range_succ]
end Sifting
end Readable.Direct
