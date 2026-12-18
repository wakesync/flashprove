-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadValid.lean: a layer's numbers fit their planes under the family wide's words (after WideValid). -/
import KL.BroadShares
set_option linter.unusedSectionVars false
namespace KL.Broad
open Finset Function Spec KL.Ints
open Sized (line across long channel dense group)
open Llama (member)
open Wide (product_le)
variable [Z : Shape] [Reach] {m w : Layer} {i t g j c : ℕ} {X : ℕ → Row} {V n : ℕ → ℤ}
theorem spacious (i) : ((outer i).roomy ∧ (outer i).target ≤ 2 ^ (outer i).shift * (8 * Z.aim.far)) ∧ inner.roomy := ⟨⟨(roomy i).1, (mul_comm ..).le⟩, (roomy i).2⟩
theorem Closes.fits {L} (h : Closes w i L) (R : Sized.Roots m) (hV : ∑ c ∈ range (Z.c + 1), V c ^ 2 ≤ L ^ 2) :
    ((outer i).Fits w V ∧ 0 ≤ word w "words/gain" ∧ round (word w "words/gain" * (outer i).length w V) 32 < 2 ^ (outer i).spill) ∧ Good m ((outer i).row w V) := by
  have e : 0 ≤ word w ("words/" ++ (outer i).name ++ "_eps") := by cases i <;> exact h.1.1
  have c := h.2.2.fits h.1.2.1 hV; have k := (spacious i).1; have := R.2.2.1
  have l := Norm.lengths (V := V) k.1 e R.2.1.1 R.2.1.2 k.2
  exact ⟨⟨h.2.1.fits k.1 e (by cases i <;> exact h.1.2.2) hV, h.1.2.1, c.1⟩, (Norm.input k.1 e this R.2.2.2 k.2).mono (by have := Z.aim.within; unfold long at *; nlinarith), l.1, l.2.2, abs_le.2 (by omega)⟩
theorem squared_le {f : ℕ → ℤ} {A} (R : Sized.Roots m) (h : ∀ c < Z.c + 1, |f c| ≤ A) : squared f ≤ (across m * A) ^ 2 := by simpa only [squared, sq] using entries_short h R.2.1.2
theorem squared_pos (f) : 0 ≤ squared f := sum_nonneg fun _ _ => mul_self_nonneg _
theorem added (R : Sized.Roots m) {x A C L k : ℤ} {U : ℕ → ℤ} (hx : |x| ≤ k) (hA : 0 ≤ A) (hV : ∑ c ∈ range (Z.c + 1), V c ^ 2 ≤ A ^ 2) (hU : ∀ c < Z.c + 1, |U c| ≤ C) (hL : k * A + across m * C ≤ L) :
    ∑ c ∈ range (Z.c + 1), (x * V c + U c) ^ 2 ≤ L ^ 2 := (@Sized.Roots.added _ _ .plain _ _ R _ _ _ _ _ _ hx hA hV hU hL).2
variable (S : Sound m w)
include S
theorem Sound.input (V) : Input (Z.c + 1) (long m (Z.aim.near + 2)) (Broad.inner.code w V · / 8) ∧ Input (Z.c + 1) (long m (Z.aim.near + 2)) (shared w (Broad.inner.code w V)) :=
  have k := S.roots.2.2; have a := (Norm.input (V := V) (L := Z.aim.near) (spacious 0).2 (S.facts.one "inner_eps" 90).1 k.1 k.2 (mul_comm ..).le).mono (L' := long m (Z.aim.near + 2)) (by have := Z.aim.within; unfold long at *; nlinarith)
  ⟨a, a.share (sigmoid_range _).2⟩
theorem Sound.ranks (l : lit w "experts" = 1) (V) : let L := logit w (Broad.inner.code w V); Ranks w L ∧ ∀ r < 8, 0 ≤ given w L r ∧ given w L r ≤ w "words/largest" [r] := (S.routed l).1.ranks S.facts fun x hx => by
  have n : (Z.c + 1 : ℕ) ≤ (91 : ℤ) ^ 2 := by have := S.roots.1; omega
  have a := cauchy (A := 245851 * (91 * 2 ^ 15)) (by norm_num) ((mul_le_mul (Norm.lengths (V := V) (L := Z.aim.near) (spacious 0).2 (S.facts.one "inner_eps" 90).1 (by omega) n (mul_comm ..).le).1
    (entries_short (A := 2 ^ 15) (fun c _ => S.facts.abs "router" (-2 ^ 15) (2 ^ 15 - 1) (n := 0) (axes := [expert, channel]) (l := [x, c]) (by simp [ranges, bytes]) inside) n) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans (by have := Z.aim.within; nlinarith [pow_le_pow_left₀ (by omega) (show 16 * Z.aim.near + 91 ≤ 245851 by omega) 2]))
  have := ((S.routed l).1.router.1 x hx).1; have := (S.facts.at "bias" [expert] 46 (l := [x]) inside).1
  exact (abs_add_le' a (B := 2 ^ 41) (abs_le.2 (by simp only [String.reduceAppend] at *; omega))).trans (by norm_num)
section
variable {name under top} (C : Curved w name under top) (hn : Input (Z.c + 1) (long m (Z.aim.near + 2)) n)
include C hn
theorem Sound.line (hg : g ≤ top) (hj : j < 128) {key} (k : key ∈ ["gate", "up"]) : |line codeFine (Broad.input m n) fun k => w (name ++ key) (under ++ g :: j :: k)| ≤ 7900000 :=
  (S.facts.loose hn).line fine_gauges ((C g hg).2.2.2 j hj key k) (by norm_num) (by linarith [S.cap.2.2])
theorem Sound.neuron : Fires m w name under n top ∧ ∀ g ≤ top, ∀ x, ∑ j ∈ range 128, (x * hidden m w name under n g j) ^ 2 ≤ 128 * (x * w ("words/" ++ name ++ "peaks") [g]) ^ 2 := by
  suffices k : ∀ g ≤ top, ∀ j < 128, _ ∧ |hidden m w name under n g j| ≤ w ("words/" ++ name ++ "peaks") [g] from ⟨fun g hg => ⟨(C g hg).1.1, fun j hj => (k g hg j hj).1⟩, fun g hg x =>
    (sum_le_card_nsmul _ _ _ fun j hj => have := abs_le.1 (k g hg j (mem_range.1 hj)).2
      (mul_pow ..).trans_le ((mul_le_mul_of_nonneg_left (sq_le_sq' this.1 this.2) (sq_nonneg x)).trans_eq (mul_pow ..).symm)).trans_eq (by simp)⟩
  intro g hg j hj
  obtain ⟨⟨⟨k, hk⟩, -, c⟩, t, p, -⟩ := C g hg
  have g1 := S.line C hn hg hj (key := "gate") (by simp); have u1 := S.line C hn hg hj (key := "up") (by simp)
  dsimp only at hk c t p
  rw [Broad.hidden]; generalize Sized.line codeFine _ _ = G at *; generalize Sized.line codeFine _ _ = U at *
  have k0 : 0 < k ∧ k ≤ 16 := by constructor <;> nlinarith
  have x : |Ints.scaled w name g G| ≤ k * 7900000 := by rw [Ints.scaled, hk, mul_assoc, Int.mul_ediv_cancel_left _ (by omega)]; exact abs_mul_le (abs_of_pos k0.1).le g1
  have := abs_le.1 (abs_mul_le (c.2 _ (by rwa [hk, Int.mul_ediv_cancel_left _ (by omega)])) u1)
  rw [show Ints.neuron w name g G U = (silu w name g (Ints.scaled w name g G) * U + 2 ^ 21) / 2 ^ 22 from rfl]
  exact ⟨⟨by omega, abs_le.2 (by omega)⟩, abs_le.2 (by omega)⟩
end
theorem Sound.brief : Brief m w := fun V _ hg _ hj => S.line S.plain.1 (S.input V).1 (Nat.le_of_lt_succ hg) hj (key := "up") (by simp)
attribute [local irreducible] Broad.factor hidden attend score given ranked
theorem Sound.output (ht : t < 32 * Reach.spans) {key A} (l : overHeads (fun h y p d => w key [c, h, y, p, d] ^ 2) ≤ A ^ 2) (hA : 0 ≤ A) : |output m w X key t c| ≤ one w "heads_root" * one w "peak" * A := by
  have p := (S.facts.one "peak" 22).1; have q := (S.facts.one "heads_root" 8).1
  rw [Broad.output, heads_product]
  refine product_le ((sum_le_card_nsmul _ _ (one w "peak" ^ 2) fun q k => ?_).trans ?_) ((heads_product _).symm.trans_le l) (by positivity)
  · have := abs_le.1 (S.attended (X := X) ht (by simpa only [mem_product, mem_range] using k : Head q.1 q.2.1 q.2.2.1 q.2.2.2)).2
    exact sq_le_sq' this.1 this.2
  · simp only [card_product, card_range, nsmul_eq_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (by have := S.counts.1; omega) (sq_nonneg _)
theorem Sound.dense {x : ℕ → ℕ → ℤ} {A} (l : ∑ g ∈ range (Z.n + 1), ∑ j ∈ range 128, x g j ^ 2 ≤ A ^ 2) (hA : 0 ≤ A) :
    |∑ g ∈ range (Z.n + 1), ∑ j ∈ range 128, hidden m w "" [] (Broad.inner.code w V · / 8) g j * x g j| ≤ one w "h_length" * A := by
  rw [← sum_product'] at l ⊢
  refine product_le ?_ l (mul_nonneg (S.facts.one _ 31).1 hA)
  rw [sum_product]
  exact le_trans (sum_le_sum fun g hg => by simpa using (S.neuron S.plain.1 (S.input V).1).2 g (Nat.le_of_lt_succ (mem_range.1 hg)) 1) (by simpa only [← mul_sum] using S.plain.2)
theorem Sound.second (hc : c < Z.c + 1) : |second m w (Broad.inner.code w V) c| ≤ 128 * one w "dense_root" * one w "h_length" := by
  refine (S.dense (A := 128 * one w "dense_root") ?_ (by have := S.facts.one "dense_root" 8; omega)).trans_eq (mul_comm ..)
  have := abs_le.1 (abs_sum_le (n := Z.n + 1) fun g _ => abs_sum_le (n := 128) fun j _ => have a := S.facts.abs "second_down" (-2 ^ 7) (2 ^ 7 - 1) (A := 128) (n := 0) (axes := [channel, Sized.dense, member]) (l := [c, g, j]) (by simp [ranges, bytes]) inside; abs_mul_le a a)
  simp only [sq (w ..)]; have := S.counts.2; rw [mul_pow]; omega
theorem Sound.chosen (hc : c < Z.c + 1) : |lit w "experts" * Broad.routed m w (Broad.inner.code w V) c| ≤ lit w "experts" * one w "routed_down_line" * (∑ r ∈ range 8, w "words/largest" [r]) * one w "loudest" := by
  rcases S.facts.kind with ⟨-, l⟩ | ⟨-, l⟩; · simp [l]
  obtain ⟨-, a, b⟩ := S.routed l
  have R := (S.ranks l V).2; have p := mul_nonneg (S.facts.one "loudest" 40).1 (S.facts.one "routed_down_line" 28).1; have z := S.facts.ok.2.2.2.2.2
  rw [l, one_mul, one_mul, mul_comm (one ..), mul_assoc, mul_comm (one ..), sum_mul, Broad.routed]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r hr => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 z) fun r k _ => have := R r (mem_range.1 k); mul_nonneg (this.1.trans this.2) p))
  have := R r ((mem_range.1 hr).trans_le z)
  replace b := b (ranked w (logit w (Broad.inner.code w V)) r) (by unfold ranked; exact Nat.lt_succ_of_le (Wide.first_is ..).1)
  refine abs_mul_le ((abs_of_nonneg this.1).trans_le this.2) ?_
  rw [← sum_product']
  refine product_le ?_ (by simpa only [sum_product] using b.2 c hc) p
  rw [sum_product]
  exact (sum_le_sum fun g hg => (S.neuron b.1 (S.input V).2).2 g (Nat.le_of_lt_succ (mem_range.1 hg)) _).trans (by rw [← mul_sum]; exact a)
theorem Sound.fits (G : Good m (X t)) (ht : t < 32 * Reach.spans) : Fits m w X t ∧ ∑ c ∈ range (Z.c + 1), ending m w X t c ^ 2 ≤ one w "end" ^ 2 := by
  have fo := S.factor (k := "o") (by simp) (squared_pos (Broad.output m w X "second_o" t))
  have fd := S.factor (k := "down") (by simp) (squared_pos (Broad.second m w (coded m w X t)))
  have mid : ∑ c ∈ range (Z.c + 1), middle m w X t c ^ 2 ≤ one w "middle" ^ 2 := added S.roots G.2.2.2 (add_nonneg (by have := Z.aim.within; omega) S.roots.2.1.1) G.2.1
    (fun c hc => abs_mul_le ((abs_of_nonneg fo.1).trans_le fo.2) (S.output ht (S.lines c hc).1 (S.facts.one _ 16).1)) (by have := S.mid; simp only [String.reduceAppend]; linarith)
  have so (l) (c) (hc) := S.output (X := X) ht ((S.lines c hc).2.1 l) (S.facts.one _ 16).1
  have a := S.facts.one "middle" 56; have b := S.facts.one "end" 56
  have fin : ∑ c ∈ range (Z.c + 1), ending m w X t c ^ 2 ≤ one w "end" ^ 2 := by
    simp only [ending, add_assoc]
    refine added S.roots (abs_of_nonneg (S.facts.one "keep" 22).1).le a.1 mid (fun c hc => ?_) S.last
    rw [add_assoc]
    refine abs_add_le' ?_ (abs_add_le' ((abs_mul_le ((abs_of_nonneg fd.1).trans_le fd.2) (le_of_eq_of_le (congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))
      (S.dense (V := middle m w X t) (S.lines c hc).2.2 (S.facts.one _ 28).1))).trans_eq (by simp only [String.reduceAppend]; ring)) (S.chosen hc))
    rcases S.facts.normed "o" (by simp) with l | ⟨l, -⟩; · simp [l]
    rw [l, one_mul]
    exact (abs_mul_le (abs_of_nonneg (S.facts.one "aside" 22).1).le (so l c hc)).trans_eq (by ring)
  have each {f : ℕ → ℤ} {A} (h : ∑ c ∈ range (Z.c + 1), f c ^ 2 ≤ A ^ 2) (k : 0 ≤ A ∧ A < 2 ^ 56) (c) (hc : c < Z.c + 1) : |f c| ≤ 2 ^ 56 :=
    (abs_le_of_sq_le_sq ((single_le_sum (f := fun c => f c ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hc)).trans h) k.1).trans k.2.le
  exact ⟨⟨fun h y p c H => ⟨fun k u => ⟨S.normed u G (by omega), S.entry u G ht H⟩, (S.sums (by simp) G H).2, (S.attended (X := X) ht H).1⟩,
    ⟨S.rooted (by simp) (squared_pos _) fun l => (add_le_add_left (squared_le S.roots fun c hc => (so l c hc).trans_eq (mul_comm ..)) _).trans_lt (S.seconds.1 l),
      S.rooted (by simp) (squared_pos _) fun l => (add_le_add_left (squared_le S.roots fun c => S.second) _).trans_lt (S.seconds.2 l)⟩,
    S.inner.fits (spacious 0).2 (S.facts.one "inner_eps" 90).1 ((S.facts.one "inner_floor" 34).imp_right le_of_lt) mid, (S.neuron S.plain.1 (S.input _).1).1,
    fun l => ⟨(S.ranks l _).1, fun x hx => (S.neuron ((S.routed l).2.2 x hx).1 (S.input _).2).1⟩, fun c hc => ⟨each mid a c hc, each fin b c hc⟩⟩, fin⟩
end KL.Broad
