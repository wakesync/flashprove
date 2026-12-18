-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatGeneralTiles.lean: ranks, shares and tiles of int_general are those of the family wide. Parts adapted from Lean (Copyright (c) 2016 Jeremy Avigad; Apache-2.0), modified by Anthropic, December 2026. -/
import KL.SeatGeneralHeads
namespace KL.Eval.General
open Finset KL.Broad
open Ints (Layer word sixteenths power codeFine)
open Spec (Reach)
variable [Z : Shape] {m w : Layer} {E : Ends}
section
variable (few : Z.e < 256) (eight : 8 ∣ Z.e + 1)
include eight
theorem experts_eq : experts = Z.e + 1 := if_neg (by omega)
theorem place_lt {e} (h : e < Z.e + 1) : place e < Z.e + 1 ∧ e / ((Z.e + 1) / 8) < 8 ∧ e % ((Z.e + 1) / 8) < (Z.e + 1) / 8 := by
  rw [place, experts_eq eight]; obtain ⟨k, u⟩ := eight; rw [u] at h ⊢; rw [Nat.mul_div_cancel_left _ (by omega)]
  have a := Nat.mod_lt e (show 0 < k by omega); have b := Nat.div_lt_of_lt_mul (mul_comm 8 k ▸ h); omega
theorem place_onto {x} (h : x < Z.e + 1) : ∃ e < Z.e + 1, place e = x := by
  unfold place; rw [experts_eq eight]; obtain ⟨k, u⟩ := eight; rw [u] at h ⊢; rw [Nat.mul_div_cancel_left _ (by omega)]
  have a : x / 8 < k := by omega
  refine ⟨k * (x % 8) + x / 8, by have := Nat.mul_le_mul_left k (show x % 8 + 1 ≤ 8 by omega); rw [Nat.mul_succ] at this; omega, ?_⟩
  rw [Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.mod_eq_of_lt a, Nat.div_eq_of_lt a]; omega
include few
theorem number_place {e} (h : e < Z.e + 1) : 0 ≤ number (place e) ∧ number (place e) < 256 ∧ ∀ x < Z.e + 1, (number (place e) < number (place x) ↔ e < x) := by
  have n {e} (h : e < Z.e + 1) : number (place e) = (e / ((Z.e + 1) / 8) * 32 + e % ((Z.e + 1) / 8) : ℕ) := by
    have := place_lt eight h; rw [number, place, experts_eq eight]; generalize e / _ = a, e % _ = b at *; omega
  have a := place_lt eight h; refine ⟨by rw [n h]; omega, by rw [n h]; omega, fun x k => ?_⟩
  have b := place_lt eight k; rw [n h, n k]; have u := Nat.div_add_mod e ((Z.e + 1) / 8); have v := Nat.div_add_mod x ((Z.e + 1) / 8)
  have : (Z.e + 1) / 8 ≤ 32 := by omega
  generalize (Z.e + 1) / 8 = k at *; generalize e / k = p, e % k = q, x / k = r, x % k = s at *
  rcases lt_trichotomy p r with c | rfl | c
  · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt c); rw [Nat.mul_succ] at this; omega
  · omega
  · have := Nat.mul_le_mul_left k (Nat.succ_le_of_lt c); rw [Nat.mul_succ] at this; omega
theorem place_inj {e x} (h : e < Z.e + 1) (k : x < Z.e + 1) (u : place e = place x) : e = x := by
  have a := (number_place few eight h).2.2 x k; have b := (number_place few eight k).2.2 e h; rw [u] at a b; omega
theorem sum_place (f : ℕ → ℤ) : ∑ e ∈ range (Z.e + 1), f (place e) = ∑ x ∈ range (Z.e + 1), f x :=
  sum_bij (fun e _ => place e) (fun _ h => mem_range.2 (place_lt eight (mem_range.1 h)).1) (fun _ a _ b => place_inj few eight (mem_range.1 a) (mem_range.1 b)) (fun _ h => let ⟨e, a, b⟩ := place_onto eight (mem_range.1 h); ⟨e, mem_range.2 a, b⟩) fun _ _ => rfl
omit few in
theorem largest_place {f : ℕ → ℤ} {e} (h : e < Z.e + 1) (top : ∀ x < Z.e + 1, f (place x) ≤ f (place e)) : Ints.largest f Z.e = f (place e) := by
  obtain ⟨a, b, -⟩ := Ints.first_is f Z.e; obtain ⟨x, c, d⟩ := place_onto eight (Nat.lt_succ_of_le a)
  exact le_antisymm (by rw [Ints.largest, ← d]; exact top x c) (b _ (Nat.le_of_lt_succ (place_lt eight h).1))
theorem shares_eq {L : ℕ → ℤ} {l : Vec ℤ} (hl : ∀ e, l e = L (place e)) {r} (hr : r < 8) : let x := (routerOf w).shares (Z.e + 1) l r; place x.1 = ranked w L r ∧ x.2 = Broad.given w L r := by
  obtain ⟨t, ht⟩ : ∃ t, t = firstMaximum l Z.e := ⟨_, rfl⟩
  obtain ⟨a, b, c⟩ := Ints.first_is l Z.e; rw [Ints.largest, ← first_eq, ← ht] at b c; rw [← first_eq, ← ht] at a; replace a := Nat.lt_succ_of_le a
  have N {e} (h : e < Z.e + 1) := number_place few eight h
  have best : Ints.largest L Z.e = l t := (largest_place eight a fun x k => by rw [← hl, ← hl]; exact b x (by omega)).trans (hl t).symm
  have gaps (e) : gap L (place e) = 256 * (l t - l e) + number (place e) - number (place t) := by
    rw [gap, largest_place (f := fun x => 256 * L x - number x) eight a fun x k => ?_, ← hl, ← hl]; · ring
    rw [← hl, ← hl]; have := b x (by omega); have := c x; have := N a; have := N k; have := (N k).2.2 t a; omega
  let z e := l e - word w "words/lift" - if t < e then 1 else 0
  have lift {e} (h : e < Z.e + 1) : lifted w L (place e) / 256 = z e := by
    rw [lifted, gaps, best]; have := N a; have := N h; have := (N a).2.2 e h; unfold z; split <;> omega
  let s e := sigmoid (z e); let p e := exp ((l t - l e - if e ≤ t then 1 else 0) / 2 ^ 10 + 1)
  have hs {e} (h : e < Z.e + 1) : sigmoidOf w L (place e) = s e := by rw [sigmoidOf, (Ints.finer_sigmoid _).2, lift h]; exact (congrFun sigmoid_eq _).symm
  have hp {e} (h : e < Z.e + 1) : powerOf L (place e) = p e := by
    rw [powerOf, Ints.finer_exp, Ints.finer_exp, gaps]; refine .trans ?_ (congrFun exp_eq _).symm; refine congrArg (fun x => power (x + 1)) ?_
    have := N a; have := N h; have := (N a).2.2 e h; split <;> omega
  let key e := 2 ^ 43 * (word w "words/by_sigmoid" * s e + w "words/bonus" [place e]) + l e
  let rank e := #{x ∈ range (Z.e + 1) | key e < key x ∨ key e = key x ∧ x < e}
  have count {e} (h : e < Z.e + 1) : #{x ∈ range (Z.e + 1) | keyOf w L (place e) < keyOf w L x} = rank e := by
    zify [rank, card_filter]; rw [← sum_place few eight]; refine sum_congr rfl fun x k => if_congr ?_ rfl rfl; replace k := mem_range.1 k
    rw [keyOf, keyOf, hs h, hs k, gaps, gaps]; have := N h; have := N k; have := (N k).2.2 e h; unfold key; omega
  have inj {e x} (h : e < Z.e + 1) (k : key e < key x ∨ key e = key x ∧ x < e) (hx : x < Z.e + 1) : rank x < rank e :=
    card_lt_card ⟨fun y u => mem_filter.2 ⟨(mem_filter.1 u).1, by have := (mem_filter.1 u).2; omega⟩, fun u => by have := (mem_filter.1 (u (mem_filter.2 ⟨mem_range.2 hx, k⟩))).2; omega⟩
  let at' r := (List.range (Z.e + 1)).findIdx (rank · = r) % (Z.e + 1)
  have low (r) : at' r < Z.e + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have ranks (r) : ranked w L r = place (at' r) := by
    obtain ⟨u, v, y⟩ := Ints.first_is (fun e => if #{x ∈ range (Z.e + 1) | keyOf w L e < keyOf w L x} = r then 1 else 0) Z.e
    obtain ⟨e, he, q⟩ := place_onto eight (Nat.lt_succ_of_le u); rw [ranked, ← q]; rw [Ints.largest, ← q] at v y; simp only [count he] at v y
    by_cases some : ∃ x ∈ List.range (Z.e + 1), decide (rank x = r)
    · have lt := List.findIdx_lt_length_of_exists some; have is := List.findIdx_getElem (w := lt); rw [List.length_range] at lt; rw [List.getElem_range, decide_eq_true_eq] at is
      have := v _ (Nat.le_of_lt_succ (place_lt eight lt).1); rw [count lt, if_pos is] at this
      have same : rank e = r := by_contra fun n => by simp [n] at this
      unfold at'; rw [Nat.mod_eq_of_lt lt]; generalize List.findIdx .. = x at *
      have := inj (x := x) he; have := inj (x := e) lt; exact congrArg _ (by omega)
    have none : at' r = 0 := by unfold at'; rw [List.findIdx_eq_length.2 fun x m => by simpa using fun k => some ⟨x, m, decide_eq_true k⟩, List.length_range, Nat.mod_self]
    have zero : place 0 = 0 := by simp [place]
    rw [none, zero]; by_contra n
    have := y 0 (by omega); rw [if_neg fun k => some ⟨e, List.mem_range.2 he, decide_eq_true k⟩] at this; split at this <;> omega
  have level' (r) : level w L r = z (at' r) / 2 ^ 16 := by rw [level, ranks, ← lift (low r)]; omega
  have all : ∑ e ∈ range (Z.e + 1), powerOf L e = ∑ e ∈ range (Z.e + 1), p e := (sum_place few eight _).symm.trans (sum_congr rfl fun _ k => hp (mem_range.1 k))
  subst ht; refine ⟨(ranks r).symm, ?_⟩
  simp only [Broad.given, Broad.total, mark, near, level', ranks, hs (low _), hp (low _), all, ite_mul, one_mul, zero_mul]; rfl
end
theorem _root_.Int.ediv_mul_right_comm_of_dvd {a b : ℤ} (h : b ∣ a) (c) : a / b * c = a * c / b := by rw [mul_comm a, Int.mul_ediv_assoc _ h, mul_comm]
theorem neurons_eq (W : Wide E m) {name under top n} (C : Curved w name under top) {i} (hi : i < (top + 1) * 128) :
    neurons (top + 1) (scales w name (top + 1)) (acts w name (top + 1)) (into w (name ++ "gate") under (top + 1)) (into w (name ++ "up") under (top + 1)) (E.bytes codeFine n) i = hidden m w name under n (i / 128) (i % 128) := by
  have line (key) : dot (E.bytes codeFine n).size (E.bytes codeFine n) (into w key under (top + 1) i) = _ := W.1 ▸ W.line codeFine n fun k => w key (under ++ i / 128 :: i % 128 :: k)
  simp only [neurons, vec_get, line, round_eq _ 21, piecewise_eq (l := fixedSteps) rfl, scales, Int.ediv_mul_right_comm_of_dvd (C (i / 128) (by omega)).1.1]; rfl
theorem tiles (n) (f : ℕ → ℕ → ℤ) : ∑ i ∈ range (n * 128), f (i / 128) (i % 128) = ∑ g ∈ range n, ∑ j ∈ range 128, f g j := split ..
variable [Reach]
theorem routed_eq (S : Sound m w) (W : Wide E m) (eight : 8 ∣ Z.e + 1) (on : Broad.lit w "experts" = 1) {x : Row} {code} (h : x.code.get = code) (c) : (tiledOf w).routed E x c = routed m w code c := by
  have few := S.facts.ok.2.2.2.2.1; have e := experts_eq eight
  let l := vec (Z.e + 1) fun e => dot (Z.c + 1) (vec (Z.c + 1) x.value) ((routerOf w).proj e) + ((routerOf w).logit_bias e - 2 ^ 41)
  have hl (e) : l e = logit w code (place e) := by subst h; rfl
  have top : largest l Z.e = Ints.largest (logit w code) Z.e := by
    obtain ⟨a, b, -⟩ := Ints.first_is l Z.e; rw [largest_eq, largest_place (f := logit w code) eight (Nat.lt_succ_of_le a) fun y k => by rw [← hl, ← hl]; exact b y (by omega), ← hl]; rfl
  simp only [TiledMLP.routed, tiledOf, if_pos on, e, W.1, vec_get, total, Nat.add_sub_cancel]
  refine sum_congr rfl fun r k => ?_; obtain ⟨a, b⟩ := shares_eq (w := w) few eight hl ((mem_range.1 k).trans_le S.facts.ok.2.2.2.2.2)
  have lt : place ((routerOf w).shares (Z.e + 1) l r).1 < Z.e + 1 := (place_lt eight (Nat.mod_lt _ (Nat.succ_pos _))).1
  refine congrArg₂ _ b ?_; rw [← tiles, ← a]; refine sum_congr rfl fun i k => ?_
  refine congrArg (fun y => _ * y * _) ((neurons_eq W ((S.routed on).2.2 _ lt).1 (mem_range.1 k)).trans (congrArg (hidden m w _ _ · _ _) (funext fun d => ?_)))
  erw [top]; rw [sigmoid_eq, round_eq _ 14, ← h]; rfl
theorem tiled_eq (aim : Z.aim = .whole) (S : Sound m w) (W : Wide E m) (eight : Broad.lit w "experts" = 1 → 8 ∣ Z.e + 1) {x : Row} {X t} (h : x.residual.get = middle m w X t ∧
    x.parallel.get = (fun c => Broad.lit w "o" * (word w "words/aside" * output m w X "second_o" t c)) ∧ x.code.get = inner.code w (middle m w X t)) :
    (tiledOf w).apply E x = (normOf w "outer" true).apply 110592 39 4 (Z.c + 1) (vec (Z.c + 1) (ending m w X t)) (vec (Z.c + 1) fun _ => 0) := by
  let y := neurons (Z.n + 1) (scales w "" (Z.n + 1)) (acts w "" (Z.n + 1)) (into w "gate" [] (Z.n + 1)) (into w "up" [] (Z.n + 1)) (E.bytes codeFine (x.code · / 8))
  have hy {i} (hi : i ∈ range ((Z.n + 1) * 128)) : y i = _ := neurons_eq W S.plain.1 (mem_range.1 hi)
  have a := (out_eq (key := "down") (stats := outward w "second_down" [] (Z.n + 1)) (parallel := none) (x := y) (y := second m w x.code) (by simp) S.facts fun c => by
    rw [second, ← tiles]; exact sum_congr rfl fun i k => by rw [hy k]; rfl).1
  simp only [TiledMLP.apply, W.1]; refine congrArg (fun V => RMSNorm.apply _ _ _ _ _ (vec _ V) _) (funext fun c => ?_)
  rw [ending, add_assoc _ (_ * plain ..), ← h.2.2, ← h.1, ← congrFun h.2.1 c]; refine congrArg _ (congrArg₂ _ (congrArg₂ _ a ?_) ?_)
  · rw [plain, ← tiles]; exact sum_congr rfl fun i k => by rw [← hy k]; rfl
  rcases S.facts.kind with ⟨-, z⟩ | ⟨-, z⟩
  · rw [if_pos (by simp [tiledOf, z]), z, zero_mul]; rfl
  · rw [if_neg (by simp [tiledOf, z]), z, one_mul, routed_eq S W (eight z) z rfl]
end KL.Eval.General
