-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadHeads.lean: the sizes of the family wide's heads under its words (after WideValid). -/
import KL.BroadSound
import KL.WideValid
set_option linter.unusedSectionVars false
namespace KL.Broad
open Finset Function Spec KL.Ints
open Sized (line across long)
open Llama (headSquares pA cA)
open Wide (product_le yA partner apart keysApart)
variable [Z : Shape] [Reach] {m w : Layer} {t r h y p c : ℕ} {X : ℕ → Row} {k : String} {n : ℕ → ℤ}
theorem Facts.one (F : Facts m w) (key bits) (k : (key, bits) ∈ singles 1 := by simp [singles]) : 0 ≤ one w key ∧ one w key < 2 ^ bits := F.words _ k
theorem Facts.at (F : Facts m w) (key axes bits) {l} (hl : List.Forall₂ (· ≤ ·) l (tops axes)) (k : Broad.words key axes bits ∈ Broad.ranges 1 := by simp [Broad.ranges, halfRanges]) : 0 ≤ w ("words/" ++ key) l ∧ w ("words/" ++ key) l < 2 ^ bits :=
  (F.ranges _ (List.mem_append_left _ k) l hl).imp_right Int.lt_of_le_sub_one
theorem Facts.loose (F : Facts m w) {L} (h : Input (Z.c + 1) L n) : Loose (L ^ 2 + 2 ^ 23) (input m n) := by
  refine ⟨fun c k => by unfold input; split_ifs; exacts [by norm_num, h.1 c k], (sum_le_sum (g := fun c => (n c - 1024) ^ 2 + if m "live/last" [c] = 1 then 2 ^ 18 else 0) fun c _ => ?_).trans ?_⟩
  · unfold input; split_ifs; exacts [by have := sq_nonneg (n c - 1024); omega, by omega]
  · rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]; have := F.last.2; have := h.2; omega
/-- Gauges.line, on the squares. -/
theorem Loose.line {code G off u S cap A} {x : List ℕ → ℤ} (hn : Loose S n) (g : Gauges code G off u) (hw : Capped G (Z.c + 1) cap x) (hA : 0 ≤ A) (h : (S + off * (Z.c + 1 : ℕ)) * cap ≤ (1024 * A) ^ 2) : |line code n x| ≤ A := by
  have p (c) (hc : c ∈ range (Z.c + 1)) := by
    have := hn.1 c (mem_range.1 hc); have q := g.2 (n c).toNat (by omega)
    rw [Int.toNat_of_nonneg this.1] at q; exact q
  have e : 65536 * Sized.line code n x = ∑ a ∈ range code.length, ∑ c ∈ range (Z.c + 1), u (n c) a * gauged G x a c := by
    rw [Sized.line, sum_comm, mul_sum, sum_comm (t := range (Z.c + 1))]
    refine sum_congr rfl fun c hc => ?_
    simp only [gauged, g.1, mul_sum, ← mul_assoc]
    rw [sum_comm]; exact sum_congr rfl fun j hj => by rw [(p c hc).1 j (mem_range.1 hj), sum_mul]
  have s := sum_le_sum fun c hc => (p c hc).2
  have l := hn.2
  rw [sum_comm, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at s
  rw [Capped, g.1] at hw
  simp only [← sum_product'] at e s hw
  have v := (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul (s.trans (show _ ≤ 4096 * (S + off * (Z.c + 1 : ℕ)) by linarith)) hw (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans (s.trans (by linarith))))
  rw [← e] at v
  exact abs_le_of_sq_le_sq (by linarith) hA
theorem heads_product (f) : overHeads f = ∑ q ∈ range (Z.p + 1) ×ˢ range 2 ×ˢ range 2 ×ˢ range 64, f q.1 q.2.1 q.2.2.1 q.2.2.2 := by simp only [overHeads, sum_product]
omit Z in
theorem ratio_eq (x) : ratio w k x = one w (k ++ "_target") / ((x + one w (k ++ "_eps")).sqrt + 1) := by simp only [ratio, one, String.append_assoc]
omit Z in
theorem plain_eq : word w ("words/plain_" ++ k) = one w ("plain_" ++ k) := by rw [one, ← String.append_assoc]; rfl
variable (S : Sound m w)
include S
theorem Sound.kind (u : k ∈ normedKinds) : ∀ q ∈ [("plain_" ++ k, 20), (k ++ "_eps", 90), (k ++ "_target", 60), (k ++ "_root", 46), (k ++ "_factor", 20)], 0 ≤ one w q.1 ∧ one w q.1 < 2 ^ q.2 := fun q a =>
  S.facts.words q (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, u, a⟩)))
theorem Sound.ratio (u : k ∈ normedKinds) (l : lit w k = 1) {x} (hx : 0 ≤ x) : factor w k x = ratio w k x ∧ (0 ≤ ratio w k x ∧ ratio w k x ≤ one w (k ++ "_factor")) ∧ ratio w k x ^ 2 * x ≤ one w (k ++ "_target") ^ 2 := by
  have a := S.kind u; simp only [List.forall_mem_cons] at a
  obtain ⟨-, e, T, R, f, -⟩ := a
  have g := (S.factors k u).2 l; have s := Norm.sqrt_is (add_nonneg hx e.1)
  have : one w (k ++ "_root") < (x + one w (k ++ "_eps")).sqrt + 1 := lt_of_pow_lt_pow_left₀ 2 (by omega) (by linarith [sq (x + one w (k ++ "_eps")).sqrt])
  have z : 0 ≤ Broad.ratio w k x := ratio_eq x ▸ Int.ediv_nonneg T.1 (by omega)
  have d : Broad.ratio w k x * (_ + 1) ≤ _ := ratio_eq x ▸ Int.ediv_mul_le _ (Int.lt_add_one_of_le s.1).ne'
  exact ⟨by rw [Broad.factor, l, ((S.facts.normed k u).resolve_left (by omega)).2, one_mul, add_zero], ⟨z, ratio_eq x ▸ Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by omega) (g.2.trans_le (mul_le_mul_of_nonneg_left (by omega) (by omega))))⟩,
    by nlinarith [pow_le_pow_left₀ (mul_nonneg z (by omega)) d 2, mul_le_mul_of_nonneg_left (show x ≤ _ from (le_add_of_nonneg_right e.1).trans s.2.2.le) (sq_nonneg (Broad.ratio w k x))]⟩
theorem Sound.factor (u : k ∈ normedKinds) {x} (hx : 0 ≤ x) : 0 ≤ factor w k x ∧ factor w k x ≤ one w (k ++ "_factor") := by
  rcases S.facts.normed k u with l | l
  · rw [Broad.factor, l, zero_mul, zero_add, plain_eq]; exact ⟨(S.kind u _ (.head _)).1, (S.factors k u).1⟩
  · have := S.ratio u l.1 hx; exact this.1 ▸ this.2.1
theorem Sound.rooted (u : k ∈ normedKinds) {x} (hx : 0 ≤ x) (h : lit w k = 1 → x + one w (k ++ "_eps") < 4 ^ 51) : Roots w k x := fun l => by
  have e := add_nonneg hx (S.kind u _ (.tail _ (.head _))).1; have s := Norm.sqrt_is e; have a := (S.ratio u l hx).2.1
  rw [String.append_assoc]
  exact ⟨⟨e, lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith [s.2.1, h l, sq (x + one w (k ++ "_eps")).sqrt])⟩, a.1, a.2.trans_lt (S.kind u (_, 20) (by simp)).2⟩
theorem Sound.sums (u : k ∈ ["q", "k", "v"]) (G : Good m (X t)) (H : Head h y p c) : |sums m w X k t [h, y, p, c]| ≤ one w "head_sum" ∧ |sums m w X k t [h, y, p, c]| ≤ 8257120 := by
  refine (fun a => ⟨a, a.trans S.first.2⟩) ?_
  unfold Broad.sums; split_ifs with q
  · have : |w ("first_" ++ k) [h, y, p, c]| ≤ 2 ^ 22 := S.facts.abs _ (-2 ^ 22) (2 ^ 22 - 1) (n := 4) (axes := Q) (List.mem_append_right _ (by have := q.1; simp at u; rcases u with rfl | rfl | rfl <;> simp_all [firsts])) inside
    exact this.trans S.first.1
  have l := S.facts.loose G.1; have a := S.cap
  exact l.line finest_gauges (S.caps k u h y p c H) (S.facts.one _ 24).1 (by linarith [a.2.1])
variable (u : k ∈ ["q", "k"])
include u
theorem Sound.signs (H : Head h y p c) : (k ∈ normedKinds ∧ k ∈ ["q", "k", "v"]) ∧ (w ("words/" ++ (k ++ "_squared")) [h, y] = 0 ∨ w ("words/" ++ (k ++ "_squared")) [h, y] = 1) ∧
    0 ≤ w ("words/" ++ k) [h, y, c] ∧ 0 ≤ w ("words/" ++ (k ++ "_most")) [h, y] ∧ 0 ≤ w ("words/" ++ (k ++ "_reach")) [h, y] ∧ 0 ≤ w ("words/" ++ (k ++ "_least")) [h, y, p, c] ∧
    ∀ g z, Head g z 0 0 → let x := w ("words/" ++ (k ++ "_together")) [g, z, h, y] * w ("words/" ++ (k ++ "_weights")) [h, y, p, c]; 0 ≤ x ∧ x ≤ 2 ^ 23 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at u
  rcases u with rfl | rfl <;> exact ⟨by simp, (fun (b : 0 ≤ _ ∧ _ < (2 : ℤ) ^ 1) => b.1.eq_or_lt.imp .symm fun _ => by omega) (S.facts.at _ Broad.H 1 inside), (S.facts.at _ [hA, yA, cA] 16 inside).1,
    (S.facts.at _ Broad.H 44 inside).1, (S.facts.at _ Broad.H 40 inside).1, (S.facts.at _ Q 19 inside).1, fun g z _ => (fun (a : 0 ≤ _ ∧ _ < (2 : ℤ) ^ 1) (b : 0 ≤ _ ∧ _ < (2 : ℤ) ^ 22) =>
      ⟨mul_nonneg a.1 b.1, mul_le_mul a.2.le b.2.le b.1 (by norm_num)⟩) (S.facts.at _ [hA, yA, hB, yB] 1 inside) (S.facts.at _ Q 22 inside)⟩
theorem Sound.squares (H : Head h y 0 0) : 0 ≤ squares m w X k t h y ∧ (∑ p ∈ range 2, ∑ c ∈ range 64,
    w ("words/" ++ (k ++ "_together")) [h, y, h, y] * w ("words/" ++ (k ++ "_weights")) [h, y, p, c] * Broad.sums m w X k t [h, y, p, c] ^ 2) ≤ squares m w X k t h y := by
  have z3 (g z) (a : g ∈ range (Z.p + 1)) (b : z ∈ range 2) := sum_nonneg fun p d => sum_nonneg fun x e =>
    mul_nonneg ((S.signs u ⟨mem_range.1 a, mem_range.1 b, mem_range.1 d, mem_range.1 e⟩).2.2.2.2.2.2 h y H).1 (sq_nonneg (Broad.sums m w X k t [g, z, p, x]))
  simp only [Broad.squares, overHeads, String.append_assoc, sq, ← mul_assoc] at z3 ⊢
  have a := mem_range.2 H.1
  exact ⟨sum_nonneg fun g a => sum_nonneg fun z => z3 g z a, (single_le_sum (fun z => z3 h z a) (mem_range.2 H.2.1)).trans (single_le_sum (fun g a => sum_nonneg fun z => z3 g z a) a)⟩
theorem Sound.normed (G : Good m (X t)) (H : Head h y 0 0) : Roots w k (Broad.squares m w X k t h y) := by
  have a := (S.signs u H).1; have e := (S.kind a.1 _ (.tail _ (.head _))).2; have z := S.facts.ok.2.2.2.1
  have : |Broad.squares m w X k t h y| ≤ _ := abs_sum_le fun g hg => abs_sum_le fun z hz => abs_sum_le fun p hp => abs_sum_le fun c hc =>
    have K : Head g z p c := ⟨hg, hz, hp, hc⟩; have b := (S.signs u K).2.2.2.2.2.2 h y H
    abs_mul_le (abs_mul_le (by simp only [String.append_assoc]; exact (abs_of_nonneg b.1).trans_le b.2) (S.sums a.2 G K).2) (S.sums a.2 G K).2
  exact S.rooted a.1 (S.squares u H).1 fun _ => by rw [abs_le] at this; dsimp only at e; omega
/-- A factor times the root of its squares is at most the target. -/
theorem Sound.under (H : Head h y 0 0) (b : w ("words/" ++ (k ++ "_squared")) [h, y] = 1) : let x := Broad.squares m w X k t h y
    Broad.factor w k x ^ 2 * x ≤ one w (k ++ "_target") ^ 2 ∧ (one w (k ++ "_target") = 0 → Broad.factor w k x = 0) := by
  have a := (S.signs u H).1.1; have l := (S.heads k u h y 0 0 H).1; have := S.facts.normed k a
  have r := S.ratio a (by dsimp only at l; omega) (S.squares (X := X) (t := t) u H).1
  exact ⟨r.1 ▸ r.2.2, fun z => by rw [r.1, ratio_eq, z, Int.zero_ediv]⟩
theorem Sound.scaled (G : Good m (X t)) (H : Head h y p c) : |w ("words/" ++ k) [h, y, c] * (Broad.factor w k (Broad.squares m w X k t h y) * Broad.sums m w X k t [h, y, p, c])| ≤
    w ("words/" ++ k) [h, y, c] * w ("words/" ++ (k ++ "_most")) [h, y] := by
  obtain ⟨a, b, x, M, -, l, -⟩ := S.signs u H
  obtain ⟨-, h1, h2, h3, h4, -⟩ := S.heads k u h y p c H
  have H' : Head h y 0 0 := by omega
  have v := S.squares (X := X) (t := t) u H'
  have f := S.factor a.1 v.1
  dsimp only at h1
  rcases b with b | b <;> simp only [b, sub_zero, one_mul] at h2 h3 h4
  · rw [← mul_assoc]
    exact (abs_mul_le ((abs_of_nonneg (mul_nonneg x f.1)).trans_le ((mul_le_mul_of_nonneg_left f.2 x).trans h2)) (S.sums a.2 G H).1).trans (by linarith)
  refine abs_mul_le (abs_of_nonneg x).le ?_
  have o := S.under (X := X) (t := t) u H' b; have T := (S.kind a.1 (k ++ "_target", 60) (by simp)).1
  have z (p) (d : p ∈ range 2) (c) (e : c ∈ range 64) := mul_nonneg ((S.signs u ⟨H.1, H.2.1, mem_range.1 d, mem_range.1 e⟩).2.2.2.2.2.2 h y H').1 (sq_nonneg (Broad.sums m w X k t [h, y, p, c]))
  replace v := (single_le_sum (z p (mem_range.2 H.2.2.1)) (mem_range.2 H.2.2.2)).trans ((single_le_sum (fun p d => sum_nonneg (z p d)) (mem_range.2 H.2.2.1)).trans v.2)
  dsimp only at o T
  rcases l.eq_or_lt with z | z
  · rw [← z] at h4; rw [o.2 (by omega)]; simpa using M
  · refine abs_le_of_sq_le_sq (le_of_mul_le_mul_right ?_ (pow_pos z 2)) M
    generalize Broad.factor w k _ = F at *
    nlinarith [o.1, mul_le_mul_of_nonneg_left v (sq_nonneg F), pow_le_pow_left₀ (by omega) h4 2, mul_le_mul_of_nonneg_left h1 (sq_nonneg (F * Broad.sums m w X k t [h, y, p, c]))]
omit u in
theorem Sound.turned (ht : t < 32 * Reach.spans) (H : Head h y p c) : ∑ p ∈ range 2, rotated m w X k t h y p c ^ 2 ≤
    one w "root" ^ 2 * ∑ p ∈ range 2, (w ("words/" ++ k) [h, y, c] * (Broad.factor w k (Broad.squares m w X k t h y) * Broad.sums m w X k t [h, y, p, c])) ^ 2 := by
  have : (Broad.turn m w "words/cos" t y c + word w "words/still") ^ 2 + Broad.turn m w "words/sin" t y c ^ 2 ≤ one w "root" ^ 2 := by
    have a := S.facts.pick; have b := S.turn.2; have s := S.facts.one "still" 1; have p0 := S.facts.at "pick" [angles] 1 (l := [0]) (by simp); have p1 := S.facts.at "pick" [angles] 1 (l := [1]) (by simp)
    have q (a) (ha : a < 2) (l : m "words/roots" [a] ≤ one w "root") := (S.turn.1 t ht a ha y H.2.1 c H.2.2.2).trans (pow_le_pow_left₀ (S.facts.model (Broad.words "roots" [angles] 14) (by simp [Broad.ranges]) [a] (by simp [Broad.words]; omega)).1 l 2)
    simp only [Broad.turn, sum_range_succ, sum_range_zero, one, String.reduceAppend] at *
    obtain ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ : w "words/pick" [0] = 1 ∧ w "words/pick" [1] = 0 ∧ word w "words/still" = 0 ∨ w "words/pick" [0] = 0 ∧ w "words/pick" [1] = 1 ∧ word w "words/still" = 0 ∨
      w "words/pick" [0] = 0 ∧ w "words/pick" [1] = 0 ∧ word w "words/still" = 1 := by omega
    all_goals simp only [x, y, z, one_mul, zero_mul, add_zero, zero_add] at b ⊢
    exacts [q 0 (by omega) b, q 1 (by omega) b, by nlinarith]
  exact le_trans (by simp [sum_range_succ, rotated]; linarith) (mul_le_mul_of_nonneg_right this (sum_nonneg fun _ _ => sq_nonneg _))
theorem Sound.entry (G : Good m (X t)) (ht : t < 32 * Reach.spans) (H : Head h y p c) : |Broad.turned m w X k t h y p c| ≤ 2 ^ 15 := by
  have b (p) (hp : p < 2) := abs_le.1 (S.scaled u G (⟨H.1, H.2.1, hp, H.2.2.2⟩ : Head h y p c))
  have b0 := sq_le_sq' (b 0 (by omega)).1 (b 0 (by omega)).2; have b1 := sq_le_sq' (b 1 (by omega)).1 (b 1 (by omega)).2
  have a := (single_le_sum (f := fun p => rotated m w X k t h y p c ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 H.2.2.1)).trans (S.turned ht H)
  obtain ⟨-, -, x, M, -⟩ := S.signs u H
  have e := (S.heads k u h y p c H).2.2.2.2.2.2.1; have r := (S.facts.one "root" 14).1
  simp only [sum_range_succ, sum_range_zero, zero_add] at a e
  have : |1024 * rotated m w X k t h y p c| ≤ _ := abs_le_of_sq_le_sq (b := w ("words/" ++ k) [h, y, c] * w ("words/" ++ (k ++ "_most")) [h, y] * one w "root" * 1449)
    (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add b0 b1) (sq_nonneg (one w "root")), sq_nonneg (w ("words/" ++ k) [h, y, c] * w ("words/" ++ (k ++ "_most")) [h, y] * one w "root")]) (by positivity)
  simp only [Broad.turned, Ints.round, abs_le] at this ⊢; omega
theorem Sound.length (G : Good m (X t)) (ht : t < 32 * Reach.spans) (H : Head h y 0 0) : 0 ≤ w ("words/" ++ (k ++ "_length")) [h, y] ∧
    ∑ a ∈ range 2 ×ˢ range 64, Broad.turned m w X k t h y a.1 a.2 ^ 2 ≤ w ("words/" ++ (k ++ "_length")) [h, y] ^ 2 := by
  obtain ⟨a, b, -, -, R, -⟩ := S.signs u H
  have K {p c} (hp : p ∈ range 2) (hc : c ∈ range 64) : Head h y p c := ⟨H.1, H.2.1, mem_range.1 hp, mem_range.1 hc⟩
  have part := S.squares (X := X) (t := t) u H
  have f := S.factor a.1 part.1; have r := (S.facts.one "root" 14).1; have e := (S.heads k u h y 0 0 H).2.2.2.2.2.2.2; have := mul_nonneg R r
  dsimp only at e
  have hy : ∑ p ∈ range 2, ∑ c ∈ range 64, (w ("words/" ++ k) [h, y, c] * (Broad.factor w k (Broad.squares m w X k t h y) * Broad.sums m w X k t [h, y, p, c])) ^ 2 ≤ (256 * w ("words/" ++ (k ++ "_reach")) [h, y]) ^ 2 := by
    rcases b with b | b
    · have hy : headSquares (w ("words/" ++ k) [h, y, ·]) (fun p c => Broad.sums m w X k t [h, y, p, c]) ≤ w ("words/" ++ (k ++ "_reach")) [h, y] ^ 2 := by
        have := S.reach k u h y H b
        unfold Broad.sums; split_ifs with e; exacts [this.1 e.1, this.2 _ (S.facts.loose G.1)]
      rw [mul_pow]; refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (by norm_num))
      simp only [headSquares, mul_sum]
      refine sum_le_sum fun p hp => sum_le_sum fun c hc => ?_
      have x := (S.signs u (K hp hc)).2.2.1; have v := (S.heads k u h y p c (K hp hc)).2.2.1
      simp only [b, sub_zero, one_mul] at v
      rw [← mul_assoc, mul_pow, mul_pow _ (Broad.sums ..), ← mul_assoc, ← mul_pow 256]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg x f.1) ((mul_le_mul_of_nonneg_left f.2 x).trans (v.trans_eq (mul_comm ..))) 2) (sq_nonneg _)
    have o := S.under (X := X) (t := t) u H b
    dsimp only at o
    rcases (S.kind a.1 (k ++ "_target", 60) (by simp)).1.eq_or_lt with z | z
    · simp only [o.2 z.symm, zero_mul, mul_zero]; simpa using sq_nonneg _
    set F := Broad.factor w k (Broad.squares m w X k t h y); set A := w ("words/" ++ (k ++ "_reach")) [h, y]
    dsimp only at z
    refine le_of_mul_le_mul_left (le_trans ?_ ((mul_le_mul_of_nonneg_left part.2 (show 0 ≤ (256 * A) ^ 2 * F ^ 2 by positivity)).trans (by nlinarith [mul_le_mul_of_nonneg_left o.1 (sq_nonneg (256 * A))]))) (pow_pos z 2)
    simp only [mul_sum]
    refine sum_le_sum fun p hp => sum_le_sum fun c hc => ?_
    obtain ⟨-, h1, -, -, -, h5, -⟩ := S.heads k u h y p c (K hp hc)
    simp only [b, one_mul] at h5 h1
    nlinarith [mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (mul_nonneg (S.signs u (K hp hc)).2.2.1 z.le) h5 2).trans ((mul_pow ..).trans_le (mul_le_mul_of_nonneg_left h1 (sq_nonneg A)))) (sq_nonneg (F * Broad.sums m w X k t [h, y, p, c]))]
  refine ⟨by omega, rounded_short (u := fun a => rotated m w X k t h y a.1 a.2) (A := one w "root" * (256 * _)) (K := 2 ^ 31) (R := 2 ^ 30) (h := 12) (by norm_num) (by norm_num) (by positivity) (by norm_num) (by simp) ?_
    (fun a _ => by simp only [Broad.turned, Ints.round, abs_eq_max_neg]; omega) (by linarith)⟩
  rw [sum_product_right, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  rw [sum_comm (s := range 2), mul_sum]
  exact sum_le_sum fun c k => S.turned ht (K (p := 0) (by simp) k)
omit u
theorem Sound.short {X'} (G : Good m (X t)) (G' : Good m (X' r)) (ht : t < 32 * Reach.spans) (hr : r < 32 * Reach.spans) (H : Head h y 0 0) : |cross m w X t X' r h y 0| ≤ 2 ^ 34 - 256 - one w "far_most" := by
  have d (z) (hz : z < 2) : |∑ p ∈ range 2, ∑ c ∈ range 64, Broad.turned m w X "q" t h z p c * Broad.turned m w X' "k" r h z p c| ≤ w "words/q_length" [h, z] * w "words/k_length" [h, z] := by
    have u := S.length (k := "q") (by simp) G ht ⟨H.1, hz, by omega, by omega⟩; have v := S.length (k := "k") (by simp) G' hr ⟨H.1, hz, by omega, by omega⟩
    rw [← sum_product']; exact product_le u.2 v.2 (mul_nonneg u.1 v.1)
  rw [cross, sub_zero]
  refine le_trans ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun z k => abs_mul_le (abs_of_nonneg ?_).le (d z (mem_range.1 k)))) (le_sub_iff_add_le.2 (S.scores.2 h H.1 y H.2.1))
  have := mem_range.1 k; exact (S.facts.at "join" [hA, yA, partner] 22 inside).1
theorem Sound.score {X' far} (G : Good m (X t)) (G' : Good m (X' r)) (ht : t < 32 * Reach.spans) (hr : r < 32 * Reach.spans) (H : Head h y 0 0) (f : far = 0 ∨ ∃ d < Reach.spans, ∃ d' < 64, far = w "words/far" [d, d']) : |cross m w X t X' r h y far| ≤ 2 ^ 34 - 256 := by
  have a := S.short G G' ht hr H
  rw [cross, sub_zero] at a
  refine (abs_sub ..).trans (le_trans (add_le_add a ?_) (sub_add_cancel _ (one w "far_most")).le)
  obtain rfl | ⟨a, ha, b, hb, rfl⟩ := f
  exacts [(S.facts.one _ 38).1, (abs_of_nonneg (S.facts.at "far" [apart Reach.spans, keysApart] 38 inside).1).trans_le (S.scores.1 _ ha _ hb)]
theorem Sound.attended (ht : t < 32 * Reach.spans) (H : Head h y p c) : (0 ≤ w "words/o" [h, y] ∧ w "words/o" [h, y] + slack < 32767 * 2 ^ (26 + Reach.more)) ∧ |attend (w "words/o" [h, y]) (Broad.score m w X t h y) (value m w X · h y p c) t| ≤ one w "peak" :=
  have a : 0 ≤ w "words/o" [h, y] := (S.facts.at "o" Broad.H 44 inside).1; have b := S.peak.2 h H.1 y H.2.1
  ⟨⟨a, by have := S.peak.1; rcases Reach.is with ⟨-, -, p⟩ | ⟨-, -, p⟩ <;> rw [p] at b ⊢ <;> omega⟩, (attend_le ht a fun r _ => by have := clamp_range (round (Broad.sums m w X "v" r [h, y, p, c]) 8 + 2 ^ 14) 9 6; rw [value, abs_le]; omega).2.trans (by rcases Reach.is with ⟨-, -, p⟩ | ⟨-, -, p⟩ <;> rw [p] at b ⊢ <;> omega)⟩
end KL.Broad
