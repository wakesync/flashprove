-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuIntsValid.lean: the sizes of the integer family's numbers under its words (after LlamaValid). -/
import KL.MenuIntsForced
import KL.LlamaValid
set_option linter.unusedSectionVars false
namespace KL.Sized
open Finset Function Spec KL.Ints
open Llama (Dial Dial.cells Dial.Sound turnBits turn_is soft headSquares spare)
variable [Z : Shape] [Reach] [Dial]
open Reach (more)
section
variable (m w : Layer)
/-- The root of the width, and half of it over a base. -/
abbrev across : ℤ := m "model/wide" [0]
abbrev long (base : ℤ) : ℤ := m "model/half_root" [0] + base
def Roots : Prop := Z.c < 8192 ∧ (0 ≤ across m ∧ (Z.c + 1 : ℕ) ≤ across m ^ 2) ∧ 0 ≤ long m 1 ∧ (Z.c + 1 : ℕ) ≤ (2 * long m 1) ^ 2
/-- What a layer needs of a row of the stream. -/
def Good (X : Row) : Prop := Input (Z.c + 1) (long m 13826) (X.code · / 8) ∧ ∑ c ∈ range (Z.c + 1), sixteenths (X.code c) ^ 2 ≤ (221184 + across m) ^ 2 ∧
  ∑ c ∈ range (Z.c + 1), ((sixteenths (X.code c) + 3) / 8) ^ 2 ≤ (27648 + across m) ^ 2 ∧ |X.carry| ≤ 2 ^ 24
/-- The last norm takes rows up to the length L. -/
def Closes (i : ℕ) (L : ℤ) : Prop := (0 ≤ word w "words/outer_eps" ∧ 0 ≤ word w "words/gain") ∧ (outer i).Suits w L ∧ (outer i).Carries w L
/-- A half with its index, none or a live expert, and its last group. -/
def Part (name : String) (under : List ℕ) (top : ℕ) : Prop :=
  name = "" ∧ under = [] ∧ top = Z.n ∨ w "mask/ints/experts" [0] = 1 ∧ name = "routed_" ∧ top = Z.r ∧ ∃ E < 512, m "live/experts" [E] = 1 ∧ under = [E]
def adds (name : String) (top : ℕ) : ℤ := ∑ g ∈ range (top + 1), 128 * (w ("words/" ++ name ++ "counts") [g] * (w ("words/" ++ name ++ "curve") [g] * 7900000 / 2 ^ 22 + 1) * 512)
/-- All that is known of a layer. -/
structure Sound : Prop where
  facts : Facts m w
  roots : Roots m
  turn : 0 ≤ word w "words/root" ∧ ∀ t < 32 * Reach.spans, ∀ c < 64, let u := word w "words/turns"; (u * m "words/cos" [t, c] + (1 - u)) ^ 2 + (u * m "words/sin" [t, c]) ^ 2 ≤ word w "words/root" ^ 2
  lines : ∀ n, Input (Z.c + 1) (long m 13826) n → ∀ g < Z.g + 1, ∀ h < Z.h + 1, ∀ p < 2, ∀ c < 64, ∀ q ∈ [("q", [g, h, p, c]), ("k", [h, p, c]), ("v", [h, p, c])], |line codeFinest n fun k => w q.1 (q.2 ++ k)| ≤ 7900000
  reach : ∀ g < Z.g + 1, ∀ h < Z.h + 1, headSquares (w "words/k" [h, ·]) (w "first_k" [h, ·, ·]) ≤ w "words/k_reach" [h] ^ 2 ∧ ∀ q ∈ [("q", [g, h]), ("k", [h])],
    let x c := w ("words/" ++ q.1) (q.2 ++ [c]); let r := w ("words/" ++ q.1 ++ "_reach") q.2
    (∀ c < 64, 0 ≤ x c ∧ x c * (word w "words/root" * 11172288 + 1) < 32638 * 2 ^ turnBits) ∧ 0 ≤ r ∧ r * word w "words/root" < (w ("words/" ++ q.1 ++ "_length") q.2 - 10) * 2 ^ turnBits ∧
    ∀ n, Input (Z.c + 1) (long m 13826) n → headSquares x (fun p c => line codeFinest n fun k => w q.1 (q.2 ++ p :: c :: k)) ≤ r ^ 2
  scores : 0 ≤ word w "words/boost" ∧ ∀ g < Z.g + 1, ∀ h < Z.h + 1, word w "words/boost" * (w "words/q_length" [g, h] * w "words/k_length" [h]) ≤ 2 ^ 34 - 256
  output : word w "words/peak" < 2 ^ 15 ∧ ∀ g < Z.g + 1, ∀ h < Z.h + 1, 0 ≤ w "words/o" [g, h] ∧ (w "words/o" [g, h] + spare) / 2 ^ (26 + more) + 1 ≤ word w "words/peak"
  mid : 0 ≤ word w "words/weight" ∧ 2 ^ 24 * (221184 + across m) + across m * (word w "words/weight" * ((Z.g + 1) * (Z.h + 1) * 128 * (word w "words/peak" * 512))) ≤ word w "words/middle"
  inner : inner.Suits w (word w "words/middle")
  alive : w "mask/ints/experts" [0] = 1 → m "live/experts" [0] = 1
  parts : ∀ {name under top}, Part m w name under top → ∀ g ≤ top, let of key := w ("words/" ++ name ++ key) [g]
    (1 + of "times" ∣ 96 ∧ 0 ≤ of "curve" ∧ of "curve" * 7900000 < 2 ^ 45 ∧ ∀ x, |x| ≤ 96 / (1 + of "times") * 7900000 → |silu w name g x| ≤ of "curve") ∧ 5 ≤ of "times" ∧ 0 ≤ of "counts" ∧
    ∀ n, Input (Z.c + 1) (long m 15362) n → ∀ j < 128, ∀ key ∈ ["gate", "up"], |line codeFine n fun k => w (name ++ key) (under ++ g :: j :: k)| ≤ 7900000
  last : 0 ≤ word w "words/keep" ∧ word w "words/keep" * word w "words/middle" + across m * (adds w "" Z.n + w "mask/ints/experts" [0] * adds w "routed_" Z.r) ≤ word w "words/end"
  outer : Closes w 1 (word w "words/end")
def cross (X : ℕ → Row) (t : ℕ) (X' : ℕ → Row) (r g h : ℕ) : ℤ := word w "words/boost" * ∑ p ∈ range 2, ∑ c ∈ range 64, query m w X t g h p c * key m w X' r h p c
end
variable {m w : Layer} {i t r g h p c : ℕ} {X : ℕ → Row} {V n : ℕ → ℤ}
theorem roomy (i) : (outer i).roomy ∧ inner.roomy :=
  have k {N : Ints.Norm} (h : N.roomy) : Norm.roomy { N with width := Z.c + 1 } := decide_eq_true ⟨Nat.succ_pos _, (of_decide_eq_true h).2⟩
  ⟨k (Llama.outer_roomy _).1, k (by decide)⟩
theorem Closes.fits {L} (h : Closes w i L) (R : Roots m) (hV : ∑ c ∈ range (Z.c + 1), V c ^ 2 ≤ L ^ 2) :
    (outer i).Fits w V ∧ (0 ≤ word w "words/gain" ∧ round (word w "words/gain" * (outer i).length w V) 32 < 2 ^ (outer i).spill) ∧ Good m ((outer i).row w V) := by
  have e : 0 ≤ word w ("words/" ++ (outer i).name ++ "_eps") := by cases i <;> exact h.1.1
  have c := h.2.2.fits h.1.2 hV; have k := (roomy i).1; have := R.2.2.1
  have l := Norm.lengths (V := V) k e R.2.1.1 R.2.1.2 (Llama.outer_roomy _).2
  exact ⟨h.2.1.fits k e (by cases i <;> exact ⟨le_rfl, (two_pow_pos 45).le⟩) hV, ⟨h.1.2, c.1⟩, (Norm.input k e this R.2.2.2 (Llama.outer_roomy _).2).mono (by unfold long at *; nlinarith), l.1, l.2.2, abs_le.2 (by omega)⟩
theorem value_le : |value w X t h p c| ≤ 2 ^ 14 := by have := clamp_range (round (opened w X "v" t [h, p, c]) 8 + 2 ^ 14) 9 6; rw [value, abs_le]; omega
theorem Roots.added (R : Roots m) {x A C L : ℤ} {U : ℕ → ℤ} {k} (hx : |x| ≤ k) (hA : 0 ≤ A) (hV : ∑ c ∈ range (Z.c + 1), V c ^ 2 ≤ A ^ 2) (hU : ∀ c < Z.c + 1, |U c| ≤ C) (hL : k * A + across m * C ≤ L) :
    0 ≤ L ∧ ∑ c ∈ range (Z.c + 1), (x * V c + U c) ^ 2 ≤ L ^ 2 :=
  have a := mul_nonneg ((abs_nonneg _).trans hx) hA; have b := mul_nonneg R.2.1.1 ((abs_nonneg _).trans (hU 0 (by omega)))
  ⟨by omega, (minkowski a b (by simp only [mul_pow, ← mul_sum]; exact mul_le_mul (sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2) hV (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)) (entries_short hU R.2.1.2)).trans (pow_le_pow_left₀ (by omega) hL 2)⟩
variable (S : Sound m w)
include S
theorem Sound.sums (G : Good m (X t)) (hg : g < Z.g + 1) (hh : h < Z.h + 1) (hp : p < 2) (hc : c < 64) : |sums w X "q" t [g, h, p, c]| ≤ 7900000 ∧ |opened w X "k" t [h, p, c]| ≤ 7900000 ∧ |opened w X "v" t [h, p, c]| ≤ 7900000 := by
  have a (q : String × List ℕ) k : |Sized.sums w X q.1 t q.2| ≤ 7900000 := S.lines _ G.1 g hg h hh p hp c hc q k
  have b (key) (m : key ∈ ["k", "v"]) := (S.facts.kv key m h hh p hp c hc).1.trans (show _ ≤ 7900000 by norm_num)
  refine ⟨a (_, _) (by simp), ?_, ?_⟩ <;> unfold opened <;> split_ifs
  exacts [b _ (by simp), a (_, _) (by simp), b _ (by simp), a (_, _) (by simp)]
theorem Sound.turned (ht : t < 32 * Reach.spans) (hc : c < 64) (y : ℕ → ℤ) : ∑ p ∈ range 2, rotated m w t y p c ^ 2 ≤ word w "words/root" ^ 2 * ∑ p ∈ range 2, y p ^ 2 :=
  le_trans (by simp [sum_range_succ, rotated]; linarith) (mul_le_mul_of_nonneg_right (S.turn.2 t ht c hc) (sum_nonneg fun _ _ => sq_nonneg _))
theorem Sound.heads (G : Good m (X t)) (ht : t < 32 * Reach.spans) (hg : g < Z.g + 1) (hh : h < Z.h + 1) : (∀ p < 2, ∀ c < 64, |query m w X t g h p c| ≤ 2 ^ 15 ∧ |key m w X t h p c| ≤ 2 ^ 15) ∧
    ∑ q ∈ range 2 ×ˢ range 64, query m w X t g h q.1 q.2 ^ 2 ≤ w "words/q_length" [g, h] ^ 2 ∧ ∑ q ∈ range 2 ×ˢ range 64, key m w X t h q.1 q.2 ^ 2 ≤ w "words/k_length" [h] ^ 2 := by
  have t0 := S.turn.1
  have one {x p c y} (hp : p < 2) (hc : c < 64) (hx : 0 ≤ x ∧ x * (word w "words/root" * 11172288 + 1) < 32638 * 2 ^ turnBits) (hy : ∀ p < 2, |y p| ≤ 7900000) : |round (x * rotated m w t y p c) turnBits| ≤ 2 ^ 15 := by
    have a := (single_le_sum (f := fun p => rotated m w t y p c ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hp)).trans ((S.turned ht hc y).trans
      (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ (7900000 ^ 2) fun p m => sq_le_sq' (abs_le.1 (hy p (mem_range.1 m))).1 (abs_le.1 (hy p (mem_range.1 m))).2) (sq_nonneg _)))
    have := abs_le.1 (abs_mul_le (abs_of_nonneg hx.1).le (abs_le_of_sq_le_sq (a := rotated m w t y p c) (b := word w "words/root" * 11172288 + 1) (by simp only [card_range, nsmul_eq_mul, Nat.cast_ofNat] at a; nlinarith) (by omega)))
    rw [Ints.round, abs_le]; rcases turn_is with n | n <;> rw [n] at hx ⊢ <;> omega
  have all {x : ℕ → ℤ} {y : ℕ → ℕ → ℤ} {R L} (h0 : 0 ≤ R) (hL : R * word w "words/root" < (L - 10) * 2 ^ turnBits) (hy : headSquares x y ≤ R ^ 2) : ∑ q ∈ range 2 ×ˢ range 64, round (x q.2 * rotated m w t (y · q.2) q.1 q.2) turnBits ^ 2 ≤ L ^ 2 := by
    refine rounded_short (u := fun q => x q.2 * rotated m w t (y · q.2) q.1 q.2) (K := 2 ^ turnBits) (R := 2 ^ (turnBits - 1)) (h := 12) (two_pow_pos _) (two_pow_pos _).le (mul_nonneg h0 t0) (by norm_num) (by simp) ?_
      (fun q _ => by rcases turn_is with n | n <;> simp only [Ints.round, abs_eq_max_neg, n] <;> omega) (by rcases turn_is with n | n <;> rw [n] at hL ⊢ <;> omega)
    rw [sum_product_right, mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
    rw [headSquares, sum_comm (s := range 2), sum_mul]
    exact sum_le_sum fun c m => by simp only [mul_pow, ← mul_sum]; linarith [mul_le_mul_of_nonneg_left (S.turned ht (mem_range.1 m) (y · c)) (sq_nonneg (x c))]
  have R := S.reach g hg h hh; have q := R.2 _ (.head _); have k := R.2 _ (.tail _ (.head _))
  simp only [query, key]
  exact ⟨fun p hp c hc => ⟨one hp hc (q.1 c hc) fun p hp => (S.sums G hg hh hp hc).1, one hp hc (k.1 c hc) fun p hp => (S.sums G hg hh hp hc).2.1⟩,
    all (x := (w "words/q" [g, h, ·])) (y := fun p c => Sized.sums w X "q" t [g, h, p, c]) q.2.1 q.2.2.1 (q.2.2.2 _ G.1),
    all (x := (w "words/k" [h, ·])) (y := fun p c => opened w X "k" t [h, p, c]) k.2.1 k.2.2.1 (by unfold opened; split_ifs; exacts [R.1, k.2.2.2 _ G.1])⟩
/-- A query may meet a key of another text. -/
theorem Sound.score {X'} (G : Good m (X t)) (G' : Good m (X' r)) (ht : t < 32 * Reach.spans) (hr : r < 32 * Reach.spans) (hg : g < Z.g + 1) (hh : h < Z.h + 1) : |cross m w X t X' r g h| ≤ 2 ^ 34 - 256 := by
  have a q k := have := ((S.reach g hg h hh).2 q k).2; ((mul_pos_iff_of_pos_right (two_pow_pos _)).1 ((mul_nonneg this.1 S.turn.1).trans_lt this.2.1)).le.trans (sub_le_self _ (by decide))
  refine (abs_mul_le (abs_of_nonneg S.scores.1).le (abs_le_of_sq_le_sq ?_ (mul_nonneg (a _ (.head _)) (a _ (.tail _ (.head _)))))).trans (S.scores.2 g hg h hh)
  rw [← sum_product', mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul (S.heads G ht hg hh).2.1 (S.heads G' hr hg hh).2.2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
theorem Sound.scale (hg : g < Z.g + 1) (hh : h < Z.h + 1) : 0 ≤ w "words/o" [g, h] ∧ w "words/o" [g, h] + spare < 32767 * 2 ^ (26 + more) := by
  have := S.output.1; have a := S.output.2 g hg h hh; rcases Reach.is with ⟨-, -, p⟩ | ⟨-, -, p⟩ <;> rw [p] at a ⊢ <;> omega
theorem Sound.input (V) : Input (Z.c + 1) (long m 15362) (Sized.inner.code w V · / 8) ∧ Input (Z.c + 1) (long m 15362) (shared m w (Sized.inner.code w V)) :=
  have k := S.roots.2.2; have a := (Norm.input (V := V) (L := 15360) (roomy 0).2 S.facts.inner.1.1 k.1 k.2 (show Llama.inner.target ≤ 2 ^ 29 * _ by decide)).mono (L' := long m 15362) (by unfold long at *; nlinarith)
  ⟨a, a.share (sigmoid_range _).2⟩
theorem Sound.logit (hr : w "mask/ints/experts" [0] = 1) {E} (hE : E < 512) (l : m "live/experts" [E] = 1) : |logit m w (Sized.inner.code w V) E| ≤ 245851 * (91 * 2 ^ 15) := by
  have n : (Z.c + 1 : ℕ) ≤ (91 : ℤ) ^ 2 := by have := S.roots.1; omega
  rw [Sized.logit, if_pos l]
  exact cauchy (by norm_num) ((mul_le_mul (Norm.lengths (V := V) (L := 15360) (roomy 0).2 S.facts.inner.1.1 (by omega) n (show Llama.inner.target ≤ 2 ^ 29 * _ by decide)).1
    (entries_short (S.facts.routed hr E hE).1 n) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans (by norm_num))
/-- The expert that wins is live. -/
theorem Sound.chosen (hr : w "mask/ints/experts" [0] = 1) (V) : Part m w "routed_" [first (Sized.logit m w (Sized.inner.code w V)) 511] Z.r := by
  have f := first_is (Sized.logit m w (Sized.inner.code w V)) 511
  refine .inr ⟨hr, rfl, rfl, _, Nat.lt_succ_of_le f.1, by_contra fun x => ?_, rfl⟩
  have := (abs_le.1 (S.logit hr (by decide) (S.alive hr))).1.trans ((f.2.1 0 (by decide)).trans_eq (if_neg x))
  omega
section
variable {name : String} {under : List ℕ} {top : ℕ} (P : Part m w name under top) (hn : Input (Z.c + 1) (long m 15362) n)
include P
theorem Sound.part : Half w name top under := by
  rcases P with ⟨rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, E, hE, -, rfl⟩; exacts [S.facts.plain, (S.facts.routed hr E hE).2]
include hn
theorem Sound.neuron (hg : g ≤ top) {j G U} (hj : j < 128) (hG : G = line codeFine n fun k => w (name ++ "gate") (under ++ g :: j :: k)) (hU : U = line codeFine n fun k => w (name ++ "up") (under ++ g :: j :: k)) :
    |G| ≤ 7900000 ∧ |U| ≤ 7900000 ∧ |scaled w name g G| < 2 ^ 27 ∧ |neuron w name g G U| ≤ w ("words/" ++ name ++ "curve") [g] * 7900000 / 2 ^ 22 + 1 ∧ |neuron w name g G U| ≤ 2 ^ 23 := by
  obtain ⟨⟨⟨k, hk⟩, -, c⟩, t, -, a⟩ := S.parts P g hg
  have g1 := hG ▸ a n hn j hj "gate" (by simp); have u1 := hU ▸ a n hn j hj "up" (by simp)
  dsimp only at hk c t
  have k0 : 0 < k ∧ k ≤ 16 := by constructor <;> nlinarith
  have x : |scaled w name g G| ≤ k * 7900000 := by rw [scaled, hk, mul_assoc, Int.mul_ediv_cancel_left _ (by omega)]; exact abs_mul_le (abs_of_pos k0.1).le g1
  have := abs_le.1 (abs_mul_le (c.2 _ (by rwa [hk, Int.mul_ediv_cancel_left _ (by omega)])) u1)
  rw [show Ints.neuron w name g G U = (silu w name g (scaled w name g G) * U + 2 ^ 21) / 2 ^ 22 from rfl]
  exact ⟨g1, u1, by omega, abs_le.2 (by omega), abs_le.2 (by omega)⟩
theorem Sound.half (hc : c < Z.c + 1) : |half w name (top + 1) under n c| ≤ adds w name top :=
  (abs_sum_le_sum_abs ..).trans (sum_le_sum fun g m => have hg := Nat.le_of_lt_succ (mem_range.1 m); abs_sum_le fun j hj =>
    abs_mul_le (abs_mul_le (abs_of_nonneg (S.parts P g hg).2.2.1).le (S.neuron P hn hg hj rfl rfl).2.2.2.1) ((S.part P).down c hc g hg j hj))
end
theorem Sound.ending (hV : 0 ≤ word w "words/middle" ∧ ∑ c ∈ range (Z.c + 1), V c ^ 2 ≤ word w "words/middle" ^ 2) : ∑ c ∈ range (Z.c + 1), ending m w V c ^ 2 ≤ word w "words/end" ^ 2 := by
  simp only [Sized.ending, add_assoc]
  refine (S.roots.added (abs_of_nonneg S.last.1).le hV.1 hV.2 (fun c hc => abs_add_le' (S.half (.inl ⟨rfl, rfl, rfl⟩) (S.input V).1 hc) ?_) S.last.2).2
  rcases S.facts.kind with ⟨-, k⟩ | ⟨-, k⟩; · simp [k]
  simpa only [k, one_mul] using S.half (S.chosen k V) (S.input V).2 hc
variable [Dial.Sound]
theorem Sound.suits {x} (u : Dial.cells = some x) (n) (hg : g < Z.g + 1) (hh : h < Z.h + 1) : let σ := w "words/o" [g, h]; let most := x.most; (soft x n).suits σ most (2 ^ 14) ∧ (soft x n).reach σ most (2 ^ 14) ≤ word w "words/peak" := by
  have a := S.scale hg hh; have b := (S.output.2 g hg h hh).2; have := S.output.1; have := (of_decide_eq_true (Dial.Sound.out x u)).2; have := (of_decide_eq_true (soft_ok (n := 0) u 0).2).2.2.2
  simp only [spare, u, show ∀ n, (soft x n).least = (soft x 0).least from fun _ => rfl, Ten.Soft.suits, Ten.Soft.reach, decide_eq_true_eq, show (soft x n).near = 1 from rfl, show (soft x n).half = 15 from rfl,
    show (soft x n).m = 19 + more from rfl, show (soft x n).shift = 40 + more from rfl] at a b this ⊢
  rcases Reach.is with ⟨-, q, p⟩ | ⟨-, q, p⟩ <;> rw [p, q] at a b ⊢ <;> omega
theorem Sound.attended (ht : t < 32 * Reach.spans) (hg : g < Z.g + 1) (hh : h < Z.h + 1) : |Llama.attended (w "words/o" [g, h]) (Sized.score m w X t g h) (value w X · h p c) t| ≤ word w "words/peak" := by
  have a := (S.output.2 g hg h hh).2
  rcases u : Dial.cells with _ | _ <;> simp only [Llama.attended, spare, u, Option.elim] at a ⊢
  exacts [(attend_le ht (S.scale hg hh).1 fun _ _ => value_le).2.trans a, (Ten.Soft.attend_le (soft_ok (n := 0) u 0).1 (soft_ok (n := 0) u 0).2 ht (S.scale hg hh).1 fun _ _ => value_le).2.trans (S.suits u _ hg hh).2]
theorem Sound.middle (G : Good m (X t)) (ht : t < 32 * Reach.spans) : 0 ≤ word w "words/middle" ∧ ∑ c ∈ range (Z.c + 1), middle m w X t c ^ 2 ≤ word w "words/middle" ^ 2 :=
  S.roots.added G.2.2.2 (add_nonneg (by decide) S.roots.2.1.1) G.2.1 (fun c hc => abs_mul_le (abs_of_nonneg S.mid.1).le
    ((abs_sum_le fun g hg => abs_sum_le fun h hh => abs_sum_le fun p hp => abs_sum_le fun k hk => abs_mul_le (S.attended ht hg hh) (S.facts.o c hc g hg h hh p hp k hk)).trans_eq (by push_cast; ring))) S.mid.2
end KL.Sized
