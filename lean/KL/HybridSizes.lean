-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridSizes.lean: the sizes of what attention and the experts compute. After SuperSizes. -/
import KL.HybridKit
import KL.HybridRules
import KL.SuperSizes
namespace KL.Super.Hybrid
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries attentionWeights expertWeights
open Nemotron.Axis (c home)
variable [Shape] {w : Layer}
namespace Attention
open Super.Attention (falling_range)
variable {x : ℕ → Row} {t g h j : ℕ} {A : ℤ}
theorem score_range : -128 * (2048 * 4095) ≤ score w x t g h j ∧ score w x t g h j ≤ 2 ^ 30 := by
  have p (c) : -(2048 * 4095) ≤ query w x t g h c * key w x j g c ∧ query w x t g h c * key w x j g c ≤ 2 ^ 23 := by
    have a : _ ≤ query w x t g h c ∧ query w x t g h c < _ := clamp_range (by omega) _; have b : _ ≤ key w x j g c ∧ key w x j g c < _ := clamp_range (by omega) _
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 a.1) (sub_nonneg.2 b.1), mul_nonneg (sub_nonneg.2 (Int.le_sub_one_of_lt a.2)) (sub_nonneg.2 (Int.le_sub_one_of_lt b.2)),
      mul_nonneg (sub_nonneg.2 a.1) (sub_nonneg.2 (Int.le_sub_one_of_lt b.2)), mul_nonneg (sub_nonneg.2 (Int.le_sub_one_of_lt a.2)) (sub_nonneg.2 b.1)]
  exact ⟨le_trans (by simp) (card_nsmul_le_sum _ _ _ fun c _ => (p c).1), (sum_le_card_nsmul _ _ _ fun c _ => (p c).2).trans (by simp)⟩
def best (w : Layer) (x : ℕ → Row) (t g h : ℕ) : ℤ := (range (t + 1)).sup' nonempty_range_add_one (score w x t g h)
theorem best_is : (∀ j < t + 1, score w x t g h j ≤ best w x t g h) ∧ ∃ j < t + 1, best w x t g h = score w x t g h j :=
  ⟨fun _ hj => le_sup' _ (mem_range.2 hj), let ⟨j, hj, e⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := t)) (score w x t g h); ⟨j, mem_range.1 hj, e⟩⟩
theorem total_range : 2 ^ 22 ≤ ∑ j ∈ range (t + 1), weight w x t g h j ∧ ∑ j ∈ range (t + 1), weight w x t g h j ≤ (t + 1 : ℕ) * 2 ^ 22 := by
  obtain ⟨-, j, hj, e⟩ := best_is (w := w) (x := x) (t := t) (g := g) (h := h)
  exact ⟨le_trans (by rw [weight, ← best, e, sub_self, (falling_range (A := 0)).2.2]) (single_le_sum (f := weight w x t g h) (fun _ _ => falling_range.1) (mem_range.2 hj)),
    (sum_le_card_nsmul _ _ _ fun _ _ => falling_range.2.1).trans (by simp)⟩
theorem mix_range {c} : let N := ∑ j ∈ range (t + 1), weight w x t g h j; let M := ∑ j ∈ range (t + 1), weight w x t g h j * value w x j g c
    |M| ≤ N * 2 ^ 14 ∧ -2 ^ 55 ≤ 2 ^ 41 / N * M ∧ 2 ^ 41 / N * M ≤ 2 ^ 41 * 16383 := by
  intro N M
  have v (j) : _ ≤ value w x j g c ∧ value w x j g c < _ := clamp_range (by omega) _
  have p : N * -2 ^ 14 ≤ M ∧ M ≤ N * 16383 := by
    simp only [N, sum_mul]; exact ⟨sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (v j).1 falling_range.1, sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by have := (v j).2; omega) falling_range.1⟩
  have n : 2 ^ 22 ≤ N := total_range.1
  have f := Int.ediv_nonneg (show (0 : ℤ) ≤ 2 ^ 41 by norm_num) (show 0 ≤ N by omega); have := Int.ediv_mul_le (2 ^ 41) (show N ≠ 0 by omega)
  have := mul_le_mul_of_nonneg_left p.1 f; have := mul_le_mul_of_nonneg_left p.2 f
  exact ⟨abs_le.2 (by omega), by linarith, by linarith⟩
theorem out_le {c} : |out w x t g h c| ≤ 2 ^ 14 := by have := mix_range (w := w) (x := x) (t := t) (g := g) (h := h) (c := c); simp only [out, near, abs_le] at *; omega
variable (F : Kept attentionWeights w)
include F
theorem lines (s : Short (x t)) (hg : g ≤ keyHead.top) (hh : h ≤ Hybrid.query.top) (hj : j ≤ 127) : |onStream (x t) (w "q") [h, g, j]| ≤ 8353600 ∧ |line width (x t).x (w "k") [g, j]| ≤ 92714 * 2105344 ∧ |line width (x t).x (w "v") [g, j]| ≤ 92714 * 2105344 :=
  ⟨F.meets s "q" [Hybrid.query, keyHead, c] (.cons hh (.cons hg (.cons hj .nil))),
   F.onRow s "k" [keyHead, c] 2105344 (by shape), F.onRow s "v" [keyHead, c] 2105344 (by shape)⟩
theorem update_le {k} (hk : k ≤ d.top) : |update w x t k| ≤ 1816300 * 2 ^ 18 := by
  have q := (F (two' "o" [d] [Hybrid.query, keyHead, c] (.length (2 ^ 18) 96 [Hybrid.query, keyHead])) (by listed)).2 [k] (.cons hk .nil)
  have p := sum_le_card_nsmul (range (Hybrid.query.top + 1)) _ _ fun h _ => sum_le_card_nsmul (range (keyHead.top + 1)) _ _ fun g _ => squares_le (n := 128) fun c _ => out_le (w := w) (x := x) (t := t) (g := g) (h := h) (c := c)
  simp only [update, line, along, List.foldr, ← sum_product', card_range, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, tops_cons, tops_nil, volume_cons, volume_nil, mul_one] at p q ⊢
  exact cauchy_scaled ⟨by omega, by positivity, by omega⟩ (by omega) q
end Attention

namespace Experts
open Super.Experts (latentCut latentBox latentCode bytes braid)
variable {x : Row} {E : ℕ} {c : ℕ → ℕ} {finer : Bool}
theorem mem_live : E ∈ live ↔ E / 64 ≤ 7 ∧ E % 64 ≤ expert.top := by simp [live]; omega
theorem over_picks {rank : ℕ → ℤ} {edge : ℤ} {n} {Z : Finset ℕ} (hc : ∀ p < n + 1, c p ∈ Z) (h : ∀ E ∈ Z, ∑ p ∈ range (n + 1), (if E = c p then 1 else 0 : ℤ) = if edge ≤ rank E then 1 else 0) (g : ℕ → ℤ) :
    ∑ p ∈ range (n + 1), g (c p) = ∑ E ∈ Z.filter fun E => (Z.filter fun E' => rank E < rank E').card ≤ n, g E := by
  have a (g : ℕ → ℤ) : ∑ p ∈ range (n + 1), g (c p) = ∑ E ∈ Z.filter (edge ≤ rank ·), g E := by
    rw [sum_filter, sum_congr rfl fun p hp => (sum_ite_eq_of_mem' Z (c p) g (hc p (mem_range.1 hp))).symm, sum_comm]
    exact sum_congr rfl fun E hE => by simpa only [sum_mul, boole_mul] using congrArg (· * g E) (h E hE)
  have k : (Z.filter (edge ≤ rank ·)).card = n + 1 := by have := a fun _ => 1; simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this; omega
  rw [a]; refine sum_congr (filter_congr fun _ he => ?_) fun _ _ => rfl
  exact ⟨fun a => Nat.le_of_lt_succ (lt_of_lt_of_eq (card_lt_card ⟨monotone_filter_right _ fun _ _ b => a.trans b.le, fun z => lt_irrefl _ (mem_filter.1 (z (mem_filter.2 ⟨he, a⟩))).2⟩) k),
    fun a => by_contra fun b => a.not_gt (k.ge.trans (card_le_card (monotone_filter_right _ fun _ _ z => (not_le.1 b).trans_le z)))⟩
/-- At most 24 picks, and no more than experts. -/
def Few : Prop := pick.top ≤ 23 ∧ pick.top < 8 * (expert.top + 1)
/-- The picks are those that rank at least as the last of them. -/
def Picks (w : Layer) (x : Row) (last : ℕ) (c : ℕ → ℕ) : Prop :=
  last ∈ live ∧ (∀ p < pick.top + 1, c p ∈ live) ∧ ∀ E ∈ live, ∑ p ∈ range (pick.top + 1), (if E = c p then 1 else 0 : ℤ) = if rank w x last ≤ rank w x E then 1 else 0
theorem exists_picks (few : Few) (w x) : ∃ last c, Picks w x last c := by
  have inj : Set.InjOn (rank w x) live := fun a ha b hb h => by have := mem_live.1 ha; have := mem_live.1 hb; unfold rank at h; omega
  obtain ⟨e₀, h₀, n⟩ : ∃ e₀ ∈ live, (live.filter (rank w x e₀ ≤ rank w x ·)).card = pick.top + 1 := by
    have lt {a b} (ha : a ∈ live) (h : rank w x a < rank w x b) : (live.filter (rank w x b ≤ rank w x ·)).card < (live.filter (rank w x a ≤ rank w x ·)).card :=
      card_lt_card ⟨monotone_filter_right _ fun _ _ z => h.le.trans z, fun z => h.not_ge (mem_filter.1 (z (mem_filter.2 ⟨ha, le_rfl⟩))).2⟩
    exact surjOn_of_injOn_of_card_le (s := live) (t := Icc 1 live.card) (fun e => (live.filter (rank w x e ≤ rank w x ·)).card)
      (fun e he => mem_coe.2 (mem_Icc.2 ⟨card_pos.2 ⟨e, mem_filter.2 ⟨he, le_rfl⟩⟩, card_filter_le ..⟩))
      (fun a ha b hb h => inj ha hb (le_antisymm (not_lt.1 fun z => (lt hb z).ne h) (not_lt.1 fun z => (lt ha z).ne' h))) (by simp)
      (mem_coe.2 (mem_Icc.2 ⟨by omega, few.2.trans_le ((show ∀ n ≤ 63, 8 * (n + 1) ≤ ((range 512).filter (· % 64 ≤ n)).card by decide +kernel) _ (by have := fits; omega))⟩))
  let o := orderEmbOfFin _ n
  refine ⟨e₀, fun k => if h : k < pick.top + 1 then o ⟨k, h⟩ else 0, h₀, fun k hk => by simpa [hk] using (mem_filter.1 (orderEmbOfFin_mem _ n ⟨k, hk⟩)).1, fun e he => ?_⟩
  rw [sum_range]
  simp only [Fin.is_lt, dite_true, Fin.eta]
  split_ifs with h
  · obtain ⟨k, rfl⟩ : e ∈ Set.range o := by rw [range_orderEmbOfFin]; simp [he, h]
    simp
  · exact sum_eq_zero fun k _ => if_neg fun z : e = o k => h (z ▸ (mem_filter.1 (orderEmbOfFin_mem _ n k)).2)
theorem Picks.sum (h : Picks w x E c) (g : ℕ → ℤ) : ∑ p ∈ range (pick.top + 1), g (c p) = ∑ E ∈ chosen w x, g E := over_picks h.2.1 h.2.2 g
theorem latent_short : (0 < (latent w x).step ∧ (latent w x).step < 2 ^ 14) ∧
    ∑ i ∈ range (bytes finer), ∑ l ∈ range 1024, (latent w x).feature (latentCode finer) i l ^ 2 ≤ (if finer then 1236 else 1066) ^ 2 := by
  refine ⟨latentCut.row_step (by decide) le_rfl .., ?_⟩
  have l := latentCut.length (by decide) le_rfl (fun l => line width x.x (w "latent") [l]) (Y := 6656) (H := 16) (by decide +kernel)
  have k (v) : 0 ≤ latentBox.code v ∧ latentBox.code v < 2 ^ 11 ∧ |latentBox.code v - 1024| ≤ |v| := by
    simp only [Box.code, latentBox]; have := le_abs_self v; have := neg_abs_le v; rw [abs_le]; omega
  have s : ∑ c ∈ range 1024, (latent w x).x c ^ 2 ≤ 6672 ^ 2 := (sum_le_sum fun c _ => sq_le_sq.2 (k _).2.2).trans l
  have p (c) (_ : c < 1024) : ∃ k < 64 * 32, (latent w x).code c / 2 ^ 0 = (k : ℕ) ∧ |(k - 1024 : ℤ)| ≤ |(latent w x).x c| := by
    have : 0 ≤ (latent w x).code c ∧ (latent w x).code c < _ ∧ _ := k _
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le this.1
    exact ⟨m, by omega, by omega, hm ▸ le_rfl⟩
  cases finer
  exacts [features_short (K := latentCode false) (a := 246) (b := 353696) (D := 10000) (· - 1024) (by decide +kernel) p s, features_short (K := latentCode true) (a := 328) (b := 597312) (D := 10000) (· - 1024) (by decide +kernel) p s]
theorem neuron_le (n) : |neuron finer w x E n| ≤ 1044225 := (rectify_range (by omega) _).trans (by norm_num)
theorem gathered_le (l) : |gathered finer w x l| ≤ 2 ^ 22 := abs_le.2 ⟨(clamp_range (by omega) _).1, (clamp_range (by omega) _).2.le⟩
variable [Bytes] (F : Kept (expertWeights finer) w)
include F
theorem both (key axes A) {l} (hl : List.Forall₂ (· ≤ ·) l (tops axes))
    (h : ∃ q ∈ expertWeights finer, q.key = key ∧ q.lines ++ q.line = axes ∧ -A ≤ q.least ∧ q.most ≤ A := by simp [expertWeights]) : |w key l| ≤ A := Hybrid.sized F key axes A hl h
theorem long (key lines line most lo hi) {l} (hl : List.Forall₂ (· ≤ ·) l (tops lines)) (m : ⟨key, lines, line, lo, hi, .length most 1 []⟩ ∈ expertWeights finer := by listed) :
    along line (w key · ^ 2) l ≤ most ^ 2 := by simpa using (F _ m).2 l hl
theorem up_le {n} (hb : piece.top + 1 = bytes finer) (hE : E ∈ live) (hn : n ≤ Hybrid.neuron.top) : |coded (bytes finer) 1024 ((latent w x).feature (latentCode finer)) (w "up") [E / 64, E % 64, n]| ≤ 1044420 := by
  obtain ⟨e1, e2⟩ := mem_live.1 hE
  have := long F "up" [home, expert, Hybrid.neuron] [piece, Axis.latent] (if finer then 845 else 979) (-128) 127 (l := [E / 64, E % 64, n]) (by shape)
  rw [along, List.foldr, List.foldr, List.foldr, Axis.latent_top, hb] at this
  exact (coded_short (by cases finer <;> simp) latent_short.2 this).trans (by cases finer <;> simp)
theorem update_le (X : ExpertRules.Extra w) {k} (hk : k ≤ d.top) : |update finer w x k| ≤ 478 * 10 ^ 11 := by
  have g : ∑ l ∈ range 1024, gathered finer w x l ^ 2 ≤ (2 ^ 27) ^ 2 := (squares_le fun l _ => gathered_le l).trans (by norm_num)
  have s := squares_le (n := Hybrid.shared.top + 1) (x := shared w x) fun l _ => rectify_range (by omega) _
  refine (abs_add_le' (line_le' (M := 2 ^ 17) (by norm_num) g (by simpa [along, -Int.reducePow] using long F "routed_out" [d] [Axis.latent] (2 ^ 17) (-32896) 32639 (.cons hk .nil))) (B := 153150000 * 196608) ?_).trans (by norm_num)
  simp only [line, mul_sum, mul_left_comm (w "shared_down_scale" _)]
  exact cauchy_scaled (m := 5376) (k := (Hybrid.shared.top + 1 : ℕ)) ⟨by omega, by positivity, by omega⟩ (by omega) (by simpa only [mul_pow, ← mul_sum, List.singleton_append] using ((mul_assoc ..).trans (congrArg _ (mul_comm ..))).symm.trans_le (X k hk))
variable (hx : Short x)
include hx
theorem shared_le {l} (hl : l ≤ Hybrid.shared.top) : |onStream x (w "shared_up") [l]| ≤ 8353600 := F.meets hx _ [Hybrid.shared] (.cons hl .nil)
theorem latent_le {l} (hl : l ≤ 1023) : |line width x.x (w "latent") [l]| ≤ 2 ^ 31 := (F.onRow hx _ [Axis.latent] 23000 (.cons hl .nil)).trans (by norm_num)
theorem logit_le (hE : E ∈ live) : |w "router_scale" [E / 64, E % 64] * line width x.x (w "router") [E / 64, E % 64]| ≤ 128 * (92714 * 260800) :=
  have ⟨e1, e2⟩ := mem_live.1 hE; abs_mul_le (both F _ [home, expert] 128 (by shape)) (F.onRow hx _ [home, expert] 260800 (by shape))
theorem score_range (hE : E ∈ live) : 5189 ≤ score w x E ∧ score w x E ≤ 2 ^ 30 + 2 ^ 22 :=
  have p := abs_le.1 (logit_le F hx hE); curve_range Curve.sigmoid_ok ⟨le_trans (by decide) p.1, p.2.trans_lt (by decide)⟩ (by decide +kernel)
theorem rank_range (hE : E ∈ live) : -2 ^ 39 ≤ rank w x E ∧ rank w x E < 2 ^ 40 + 2 ^ 32 := by
  obtain ⟨e1, e2⟩ := mem_live.1 hE
  have := score_range F hx hE; have := abs_le.1 (both F "bonus" [home, expert] (2 ^ 22) (l := [E / 64, E % 64]) (by shape)); rw [rank]; omega
theorem shares_le (few : Few) (h : Picks w x E c) {N T} (hN : N = 2 ^ 24 * ((latent w x).step * (latent w x).step)) (hT : T = ∑ E ∈ chosen w x, score w x E) :
    (0 ≤ N ∧ 0 < T ∧ T ≤ 2 ^ 35 ∧ N < 2 ^ 40 * T) ∧ (∀ p < pick.top + 1, |score w x (c p) * w "expert_scale" [c p / 64, c p % 64] * (N / T)| + 2 ^ 43 / 2 < 2 ^ 62) ∧
    ∀ j ≤ 4, ∀ l ≤ 255, |down finer w x j l| ≤ 327692 * (1044225 * 389 * 4100) := by
  have := few.1; have d := (latent_short (finer := finer) (w := w) (x := x)).1
  have := mul_pos d.1 d.1; have := mul_le_mul d.2.le d.2.le d.1.le (by norm_num)
  have s (p) (hp : p ∈ range (pick.top + 1)) := score_range F hx (h.2.1 p (mem_range.1 hp))
  have t (p) (hp : p ∈ range (pick.top + 1)) : score w x (c p) ≤ T := by rw [hT, ← h.sum]; exact single_le_sum (f := fun p => score w x (c p)) (fun p hp => by have := s p hp; omega) hp
  have := s 0 (by simp); have := t 0 (by simp)
  have r : 0 ≤ N / T := Int.ediv_nonneg (by omega) (by omega)
  have u := Int.ediv_mul_le N (show T ≠ 0 by omega)
  have v (p) (hp : p ∈ range (pick.top + 1)) : |score w x (c p) * w "expert_scale" [c p / 64, c p % 64] * (N / T)| ≤ 640 * (score w x (c p) * (N / T)) := by
    rw [mul_right_comm, mul_comm 640]; exact abs_mul_le (abs_of_nonneg (mul_nonneg (by have := s p hp; omega) r)).le (both F _ [home, expert] 640 (by obtain ⟨e1, e2⟩ := mem_live.1 (h.2.1 p (mem_range.1 hp)); shape))
  refine ⟨⟨by omega, by omega, by rw [hT, ← h.sum]; exact (sum_le_card_nsmul _ _ _ fun p hp => (s p hp).2).trans (by simp; omega), by omega⟩, fun p hp => ?_, fun j hj l hl => ?_⟩
  · have := mul_le_mul_of_nonneg_right (t p (mem_range.2 hp)) r; have := v p (mem_range.2 hp); rw [mul_comm T] at *; omega
  have k : ∑ p ∈ range (pick.top + 1), 2 ^ 43 * |share w x (c p)| ≤ ∑ p ∈ range (pick.top + 1), (640 * (score w x (c p) * (N / T)) + 2 ^ 42) := sum_le_sum fun p hp => by
    have := abs_le.1 (v p hp); have := le_abs_self (share w x (c p)); rw [share, ← hN, ← hT, near, abs_eq_max_neg]; omega
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, h.sum (score w x), ← hT, sum_const, card_range, nsmul_eq_mul, mul_comm T] at k
  rw [down, ← h.sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun p hp => abs_mul_le le_rfl (have ⟨e1, e2⟩ := mem_live.1 (h.2.1 p (mem_range.1 hp))
    line_le' (A := 1044225 * 389) (by norm_num) ((sum_le_sum fun n _ => (mul_pow ..).trans_le (mul_le_mul_of_nonneg_right (sq_le_sq.2 ((neuron_le n).trans (le_abs_self _))) (sq_nonneg _))).trans (by
      have := long F "grade" [home, expert] [Hybrid.neuron] 389 (-128) 127 (.cons e1 (.cons e2 .nil))
      rw [← mul_sum, mul_pow]; exact mul_le_mul_of_nonneg_left this (sq_nonneg _))) (long F "down" [home, expert, strand, narrow] [Hybrid.neuron] 4100 (-128) 127 (by shape)))).trans ?_)
  rw [← sum_mul]; omega
theorem braided_le (few : Few) {q l} (hq : q ≤ 3) (hl : l ≤ 255) : |∑ j ∈ range 5, braid q j * down finer w x j l| ≤ 39 * 10 ^ 17 := by
  obtain ⟨E, c, h⟩ := exists_picks few w x
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j hj => abs_mul_le le_rfl ((shares_le F hx few h rfl rfl).2.2 j (Nat.le_of_lt_succ (mem_range.1 hj)) l hl)).trans ?_)
  revert q; decide +kernel
end Experts
end KL.Super.Hybrid
