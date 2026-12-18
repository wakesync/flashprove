-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryValid.lean: the sizes of q, k, scores and a layer's middle at every length (after KL/TenValid). -/
import KL.Every
import KL.TenTotal
namespace KL.Every
open Finset Function Spec Ten
open Ints hiding Norm Input sixteenths Heads
open Llama (headSquares)

section
variable (S : Settings) (G : Longer) (L : Block) (Z : Sizes)
def rows : List ℕ := List.range (max S.cos.size S.sin.size)
/-- The largest cos² + sin², and the largest warmth. -/
def spin : ℤ := (rows S).foldl (fun m k => max m (S.turn k)) 0
def spins (x : ℤ) : Bool := 0 ≤ x ∧ (rows S).all (S.turn · ≤ x)
def heat : ℤ := G.warmth.foldl max 0
/-- The shift of q takes the warmth's bits too. -/
def warmed : Heads := if L.rotary then L.q else { L.q with shift := L.q.shift + G.bits }
def hot : ℤ := if L.rotary then Z.root else heat G
/-- Under any warmth q keeps 15 bits, and the scores keep the bound. -/
def keeps (bound : ℤ) : Bool := (L.rotary ∨ 0 ≤ heat G ∧ within G.warmth (heat G) ∧ L.q.scale.foldl max 0 * (heat G * S.most) / 2 ^ (L.q.shift + G.bits) + 1 ≤ 2 ^ 15) ∧
  ∀ g < Dims.queries, ∀ h < Dims.heads, |L.boost| * ((warmed G L).length (Dims.heads * g + h) (hot G L Z) * L.k.length h Z.root) ≤ bound
/-- All that is known of a layer. -/
structure Sound (N : Norm) (bound : ℤ) (w : Layer) : Prop where
  ten : Ten.Sound S L N Z w
  turned : ∀ t, ∀ c < 64, ∀ y, ∑ p ∈ range 2, rotated S L t y p c ^ 2 ≤ Z.turn * ∑ p ∈ range 2, y p ^ 2
  keeps : keeps S G L Z bound
end
variable {S : Settings} {G : Longer} {L : Block} {J : Join} {N : Norm} {Z : Sizes} {w : Layer} {t r g h p c : ℕ} {X : ℕ → Row} {bound : ℤ} {Q : Heads}
theorem turned_of {x} (h : spins S x) (t c y) : ∑ p ∈ range 2, rotated S L t y p c ^ 2 ≤ (L.sizes x).turn * ∑ p ∈ range 2, y p ^ 2 := by
  obtain ⟨h0, h⟩ := of_decide_eq_true h
  simp only [rotated, Block.sizes]; split_ifs; swap; · rw [one_mul]
  have : S.turn (64 * t + c) ≤ x := by
    by_cases m : 64 * t + c < max S.cos.size S.sin.size; · exact of_decide_eq_true (List.all_eq_true.1 h _ (List.mem_range.2 m))
    rw [Settings.turn, Array.getD, Array.getD, dif_neg (by omega), dif_neg (by omega)]; simpa using h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right this (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [Settings.turn, sum_range_succ, sum_range_zero, if_true, one_ne_zero, if_false]; linarith
theorem head_short {k turn root} {x y : ℕ → ℕ → ℤ} (s : 0 < Q.shift) (r : 0 ≤ root ∧ 0 ≤ turn ∧ turn ≤ root ^ 2) (hx : ∀ c < 64, ∑ p ∈ range 2, x p c ^ 2 ≤ turn * ∑ p ∈ range 2, y p c ^ 2)
    (hy : headSquares (fun c => Q.scale.getD (64 * k + c) 0) y ≤ Q.reach.getD k 0 ^ 2) : ∑ q ∈ range 2 ×ˢ range 64, round (Q.scale.getD (64 * k + q.2) 0 * x q.1 q.2) Q.shift ^ 2 ≤ Q.length k root ^ 2 := by
  refine rounded_short (u := fun q => Q.scale.getD (64 * k + q.2) 0 * x q.1 q.2) (h := 12) (two_pow_pos Q.shift) (two_pow_pos (Q.shift - 1)).le (mul_nonneg (abs_nonneg (Q.reach.getD k 0)) r.1) (by norm_num) (by simp) ?_
    (fun q _ => (round_near s).1) (by have := Int.lt_ediv_add_one_mul_self (|Q.reach.getD k 0| * root) (two_pow_pos Q.shift); have := (round_near (x := 0) s).2; unfold Heads.length; linarith)
  rw [sum_product_right, mul_pow, sq_abs]
  refine le_trans ?_ (mul_le_mul hy r.2.2 r.2.1 (sq_nonneg _))
  rw [headSquares, sum_comm (s := range 2), sum_mul]
  exact sum_le_sum fun c m => by simp only [mul_pow, ← mul_sum]; linarith [mul_le_mul_of_nonneg_left (hx c (mem_range.1 m)) (sq_nonneg (Q.scale.getD (64 * k + c) 0))]
theorem entry_le {k turn most} {x y : ℕ → ℤ} (su : Q.suits turn most) (t0 : 0 ≤ turn) (hx : ∑ p ∈ range 2, x p ^ 2 ≤ turn * ∑ p ∈ range 2, y p ^ 2) (hy : ∀ p < 2, |y p| ≤ most) (hp : p < 2) :
    |round (Q.scale.getD k 0 * x p) Q.shift| ≤ 2 ^ 15 := by
  have s := Ints.Norm.sqrt_is (q := 2 * turn * most ^ 2) (by positivity); have su := of_decide_eq_true su
  have a := (single_le_sum (f := fun p => x p ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hp)).trans (hx.trans
    (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (most ^ 2) fun p m => sq_le_sq' (abs_le.1 (hy p (mem_range.1 m))).1 (abs_le.1 (hy p (mem_range.1 m))).2) t0))
  exact (Ten.round_le (abs_mul_le (within_le su.2.1 k su.1) (abs_le_of_sq_le_sq (by simp only [card_range, nsmul_eq_mul, Nat.cast_ofNat] at a; linarith) (by omega)))).trans su.2.2
attribute [local irreducible] line Ints.round rotated headSquares Capped Settings.most
variable (K : Sound S G L Z N bound w)
include K
theorem Sound.keys (H : Good S N (X t)) (hh : h < Dims.heads) : (∀ p < 2, ∀ c < 64, |key S G L w X t h p c| ≤ 2 ^ 15) ∧ ∑ q ∈ range 2 ×ˢ range 64, key S G L w X t h q.1 q.2 ^ 2 ≤ L.k.length h Z.root ^ 2 := by
  obtain ⟨r0, t0, tr, -, sk, -⟩ := (of_decide_eq_true K.ten.fits).1
  have o := of_decide_eq_true (of_decide_eq_true K.ten.ok).1.2.1; have R := K.ten.reach 0 Dims.sizes.2.1.1 h hh
  exact ⟨fun p hp c hc => entry_le (x := fun p => rotated S L (t % G.chunk) (fun p => opened S w X "k" t [h, p, c]) p c) sk t0 (K.turned _ c hc _) (fun p hp => (K.ten.sums H (g := 0) Dims.sizes.2.1.1 hh hp hc).2.1) hp,
    head_short (by omega) ⟨r0, t0, tr⟩ (x := fun p c => rotated S L (t % G.chunk) (fun p => opened S w X "k" t [h, p, c]) p c) (y := fun p c => opened S w X "k" t [h, p, c]) (fun c hc => K.turned _ c hc _)
      (by unfold opened; split_ifs; exacts [R.1, (R.2 _ H.1).2])⟩
theorem Sound.queries (H : Good S N (X t)) (hg : g < Dims.queries) (hh : h < Dims.heads) : (∀ p < 2, ∀ c < 64, |query S G L w X t g h p c| ≤ 2 ^ 15) ∧
    ∑ q ∈ range 2 ×ˢ range 64, query S G L w X t g h q.1 q.2 ^ 2 ≤ (warmed G L).length (Dims.heads * g + h) (hot G L Z) ^ 2 := by
  obtain ⟨r0, t0, tr, sq, -⟩ := (of_decide_eq_true K.ten.fits).1
  have o := of_decide_eq_true (of_decide_eq_true K.ten.ok).1.1; have R := ((K.ten.reach g hg h hh).2 _ H.1).1; have k := (of_decide_eq_true K.keeps).1
  have b (p hp c hc) := (K.ten.sums H hg hh (p := p) (c := c) hp hc).1
  simp only [query, warmed, hot]; split_ifs with u
  · exact ⟨fun p hp c hc => entry_le (x := fun p => rotated S L (t % G.chunk) (fun p => Ten.sums S w X "q" t [g, h, p, c]) p c) sq t0 (K.turned _ c hc _) (fun p hp => b p hp c hc) hp, head_short (by omega) ⟨r0, t0, tr⟩
      (x := fun p c => rotated S L (t % G.chunk) (fun p => Ten.sums S w X "q" t [g, h, p, c]) p c) (y := fun p c => Ten.sums S w X "q" t [g, h, p, c]) (fun c hc => K.turned _ c hc _) R⟩
  obtain ⟨h0, wm, k⟩ := k.resolve_left u; have wm : |G.warm t| ≤ heat G := within_le wm _ h0; have sq := of_decide_eq_true sq
  refine ⟨fun p hp c hc => (Ten.round_le (abs_mul_le (within_le sq.2.1 _ sq.1) (abs_mul_le wm (b p hp c hc)))).trans k, head_short (Q := { L.q with shift := L.q.shift + G.bits }) (by dsimp only; omega) ⟨h0, sq_nonneg _, le_rfl⟩
    (x := fun p c => G.warm t * Ten.sums S w X "q" t [g, h, p, c]) (y := fun p c => Ten.sums S w X "q" t [g, h, p, c]) (fun c _ => ?_) R⟩
  simp only [mul_pow, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 wm).1 (abs_le.1 wm).2) (sum_nonneg fun _ _ => sq_nonneg _)
theorem Sound.score (H : Good S N (X t)) (H' : Good S N (X r)) (hg : g < Dims.queries) (hh : h < Dims.heads) : |score S G L w X t g h r| ≤ bound := by
  have f := of_decide_eq_true K.keeps; have := (of_decide_eq_true K.ten.fits).1.1
  have : 0 ≤ hot G L Z := by unfold hot; split_ifs with u; exacts [this, (f.1.resolve_left u).1]
  refine (abs_mul_le le_rfl (abs_le_of_sq_le_sq ?_ (by unfold Heads.length; positivity))).trans (f.2 g hg h hh)
  rw [← sum_product', mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul (K.queries H hg hh).2 (K.keys H' hh).2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
theorem Sound.middle (H : Good S N (X t)) (o : ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ p c, |attended S G L J w X t g h p c| ≤ Z.peak) : 0 ≤ L.first N Z ∧ ∑ c ∈ range Dims.width, middle S G L J w X t c ^ 2 ≤ L.first N Z ^ 2 :=
  Within.add (.times H.2.2 ⟨(N.wide_nonneg K.ten.before).2, K.ten.less ▸ H.2.1⟩) (.times le_rfl (.mono
    (.sum fun g hg => .sum fun h hh => .sum fun p hp => .sum fun k hk => .times (o g hg h hh p k) (K.ten.narrow.1 g hg h hh p hp k hk)) (le_of_eq (by simp; ring))))
end KL.Every
