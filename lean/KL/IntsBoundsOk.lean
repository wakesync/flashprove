-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsBoundsOk.lean: what the rooms on bounds give. -/
import KL.IntsCurve
import KL.IntsOnce
namespace KL.Ints
open Finset Function Spec
open Nemotron hiding Layer Row cell
variable {W : World} {i : ℕ} {e : Env}
def Leaves (W : World) (qs : List Room) : Prop := ∀ q ∈ qs, ∀ e, Ok e → 0 ≤ q.a.val W e
theorem sqrt_lt {x y : ℤ} (hy : 0 ≤ y) (h : x + 1 ≤ y * y) (hx : 0 ≤ x) : x.sqrt + 1 ≤ y := by
  have := Norm.sqrt_is hx; by_contra; nlinarith
theorem Norm.of_rooms {N : Norm} {length : Ex} {L M : ℤ} (h : Leaves W (N.rooms i length)) (ok : N.roomy) (hf : N.floor (W.weights i) ≤ if N.name = "outer" then word (W.weights i) "words/longest" else 2 ^ N.root - 1) (hL : ∀ e, length.val W e = M) (hM : 0 ≤ L ∧ L ≤ M)
    (he : 0 ≤ word (W.weights i) ("words/" ++ N.name ++ "_eps")) (hw : 0 ≤ word (W.weights i) "words/longest" ∧ 0 ≤ word (W.weights i) "words/gain") (hr : 0 < N.root) :
    N.Suits (W.weights i) L ∧ (N.name = "outer" → N.Carries (W.weights i) L) := by
  have t : 0 ≤ N.target := (of_decide_eq_true ok).2.1
  have a := h _ (.head _) _ ok_zero
  have sq : L ^ 2 ≤ M * M := by nlinarith
  have r : (2 : ℤ) ≤ 2 ^ N.root := le_self_pow₀ (by norm_num) hr.ne'
  values [atMost] at a
  have least : N.target / N.longest (W.weights i) 0 < 2 ^ N.m := by
    have s := Norm.sqrt_is (q := 0 ^ 2 + word (W.weights i) ("words/" ++ N.name ++ "_eps")) (by omega)
    have d := Int.ediv_nonneg t (two_pow_pos N.m).le
    have l : N.target / 2 ^ N.m < N.longest (W.weights i) 0 := lt_max_of_lt_left (by by_contra; nlinarith)
    exact Int.ediv_lt_of_lt_mul (by omega) (mul_comm _ (2 ^ N.m : ℤ) ▸ (Int.ediv_lt_iff_lt_mul (two_pow_pos _)).1 l)
  simp only [Norm.rooms] at h
  split_ifs at h hf with o
  · have b := h _ (.tail _ (.head _)) _ ok_zero; have c := h _ (.tail _ (.tail _ (.head _))) _ ok_zero; have d := h _ (.tail _ (.tail _ (.tail _ (.head _)))) _ ok_zero
    values [atMost, hL] at b c d
    have l : N.longest (W.weights i) L ≤ word (W.weights i) "words/longest" := max_le (sqrt_lt hw.1 (by omega) (by positivity)) hf
    have := mul_le_mul_of_nonneg_left l hw.2
    exact ⟨⟨least, by omega⟩, fun _ => by unfold Norm.Carries; omega⟩
  · have b := h _ (.tail _ (.head _)) _ ok_zero
    values [atMost, hL] at b
    exact ⟨⟨least, (max_le (sqrt_lt (y := 2 ^ N.root - 1) (by omega) (by nlinarith) (by positivity)) (by omega)).trans_lt (by omega)⟩, fun c => (o c).elim⟩
theorem curve_of_rooms {half} {g : Var} (hg : g.name = 16) (hW : Based boundData W) (h : Leaves W (curveRooms i half g)) (z : ∀ a ∈ curveZeros i half g, ∀ e, Ok e → a.val W e = 0)
    (r : ∀ r ∈ curveRanges half g, r.Holds (W.weights i)) {k} (hk : k ≤ g.top) : let w := W.weights i; let C := w ("words/" ++ half ++ "curve") [k]
    1 + w ("words/" ++ half ++ "times") [k] ∣ 96 ∧ 0 ≤ C ∧ C * 7900000 < 2 ^ 45 ∧ ∀ x, |x| ≤ 96 / (1 + w ("words/" ++ half ++ "times") [k]) * 7900000 → |silu w half k x| ≤ C := by
  intro w C
  simp only [curveRooms, curveZeros, curveRanges, List.map, List.cons_append, List.nil_append, List.forall_mem_cons] at h z r
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := List.forall_mem_cons.1 h |>.imp_right fun h => by simpa only [List.forall_mem_cons] using h
  have E := ok_zero.update hk
  have low (f j) (hj : j < 27) : (lowCoef i half g f).val W (update (update (fun _ => 0) g k) planeAxis (j + 1)) = w ("words/" ++ half ++ "silu") [k, f, j + 1] := by simp [lowCoef, coefAt, hg, hj, w]
  have P (j) (hj : j < 27) := E.update (v := planeAxis) (i := j + 1) (by simp; omega)
  have z3 := z.2.2.1 _ E; have h3 := h3 _ E; have h6 := h6 _ E
  have f0 := (r.2.2.1 [k] (.cons hk .nil)).1; have c0 := (r.2.2.2.1 [k] (.cons hk .nil)).1
  simp [atMost, onGroup] at z3 h3 h6 f0 c0
  have dv : w ("words/" ++ half ++ "gates") [k] * (1 + w ("words/" ++ half ++ "times") [k]) = 96 := by simpa [w] using sub_eq_zero.1 z3
  refine ⟨Dvd.intro_left _ dv, by simpa [C, w] using c0, by simp only [C, w]; omega, fun x hx => ?_⟩
  rw [← dv, Int.mul_ediv_cancel _ (by rintro q; rw [q] at dv; omega)] at hx
  refine curve_cells (c := fun f j => w ("words/" ++ half ++ "silu") [k, f, j]) (H := w ("words/" ++ half ++ "half_silu") [k]) (G := w ("words/" ++ half ++ "grain") [k]) (F := w ("words/" ++ half ++ "farthest") [k])
    (fun j m => (low 1 j m).symm.trans (z.1 _ (P j m))) (fun j m => ?_) (fun j m => ⟨?_, ?_⟩) ⟨by simpa [w] using f0, by simp only [w]; omega⟩ (fun s hs n hn u hu => ?_) hx
  · have := z.2.1 _ (P j m); rw [Ex.val_sub, Ex.val_mul, low 2 j m, low 0 j m] at this; simpa [onGroup, hg, w, sub_eq_zero] using this
  · have := h1 _ (P j m); simpa [atMost, low 0 j m] using this
  · have := h2 _ (P j m); simp only [atMost, Ex.val_sub, Ex.val_mul, low 0 j m] at this; simpa [onGroup, hg, w, m] using this
  have Q := ((E.update (v := sideAxis) (i := s) (by simp; omega)).update (v := cellAxis) (i := n) (by simp; omega)).update (v := endAxis) (i := u) (by simp; omega)
  have form (f) : (Ex.sum planeAxis (datum "curve/ends" [sideAxis, cellAxis, endAxis, planeAxis] * coefAt i half g f)).val W (update (update (update (update (fun _ => 0) g k) sideAxis s) cellAxis n) endAxis u) =
      formAt (fun f j => w ("words/" ++ half ++ "silu") [k, f, j]) (cellEnd s n u) f := by
    rw [Ex.val_sum, sum_congr rfl fun j m => by rw [Ex.val_mul, hW.datum (vs := [sideAxis, cellAxis, endAxis, planeAxis]) (Q.update (Nat.le_of_lt_succ (mem_range.1 m))) (.head _)], formAt]
    rw [planeAxis_top, sum_range_succ', add_comm]
    exact congrArg₂ _ (by simp [coefAt, hg, w]) (sum_congr rfl fun j _ => by simp [coefAt, hg, w, mul_comm])
  have a := h4 _ Q; have b := h5 _ Q
  simp only [atMost, curveEnds, Ex.val_sub, Ex.val_add, Ex.val_mul, form] at a b
  simp [onGroup, hg] at a b
  simp only [curveAt, abs_le, C, w] at a b ⊢
  by_cases q : n = 18 <;> by_cases q' : u = 1 <;> interval_cases s <;> simp [q, q'] at a b ⊢ <;> constructor <;> linarith
theorem Cap.stored {q : Cap} {D} (ok : q.ok) (hW : Based D W) (h : (q.rules i).Hold W) (hw : q.Bytes (W.weights i)) {l} (hl : List.Forall₂ (· ≤ ·) l (tops q.lines)) {a c} (m : a < q.gauge.length) (m' : c ≤ q.channel.top) :
    W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (l ++ [a, c]) = gauged q.gauge (fun k => W.weights i q.key (l ++ k)) a c ∧ |W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (l ++ [a, c])| ≤ 960 * 128 := by
  have o := of_decide_eq_true ok
  obtain ⟨e, he, rfl⟩ := exists_env o.1 hl
  have b := (Cap.parts ok hw he).2.1 a m c (by omega)
  have he := (he.update (v := gaugeAxis q.gauge.length) (i := a) (by simp; omega)).update m'
  have z := (h.of_all (.head _) _ he).zero _ (.head _)
  rw [Ex.val_sub, (Cap.parts ok hw he).1] at z
  values [update_other (u := gaugeAxis _) (v := q.channel) (by simp [o.2.2.1]), map_update (v := q.channel) fun v m => o.2.2.1 ▸ (o.2.1 v m).2.1, map_update (v := gaugeAxis _) fun v m => (o.2.1 v m).2.2] at z
  have := eq_of_small z (hW.small ..) (b.trans (by norm_num))
  exact ⟨this, this ▸ b⟩
theorem halves_sum (f : ℕ → ℕ → ℤ) : ∑ k ∈ range 128, f (k / 64) (k % 64) = ∑ p ∈ range 2, ∑ c ∈ range 64, f p c := by
  rw [sum_range_add _ 64 64, sum_range_succ _ 1, sum_range_one]
  exact congrArg₂ _ (sum_congr rfl fun c m => by have := mem_range.1 m; congr 1 <;> omega) (sum_congr rfl fun c m => by have := mem_range.1 m; congr 1 <;> omega)
theorem Heads.of_rooms {Q : Heads} (hW : Based boundData W) (h : Leaves W (Q.rooms i)) (he : Ok e) (p : Q.p = ⟨1, 13⟩) (c : Q.c = ⟨63, 14⟩) (d : Q.channel.name = 6) (hs : ∀ v ∈ Q.hs, 10 < v.name ∧ v.name < 34 ∧ v.name ≠ 13 ∧ v.name ≠ 14)
    (ht : ∀ a b a' b', Q.times.val W (update (update (update (update e Q.p a) Q.c b) pB a') cB b') = 1) {L : ℤ} (hL : L ^ 2 + (Q.channel.top + 1 : ℕ) * 9770 ≤ Q.often * 2 ^ 20) (often : 0 < Q.often)
    (y : ∀ a < 2, ∀ b < 64, ∀ j < 3, ∀ k ≤ Q.channel.top, W ⟨.cell, i, Q.key ++ "/ints_gauge"⟩ (Q.hs.map e ++ [a, b, j, k]) = gauged gaugeFinest (fun l => W.weights i Q.key (Q.hs.map e ++ a :: b :: l)) j k) :
    let w := W.weights i; let s b := w ("words/" ++ Q.key) (Q.hs.map e ++ [b]); let r := w ("words/" ++ Q.key ++ "_reach") (Q.hs.map e)
    (Q.first → ∑ a ∈ range 2, ∑ b ∈ range 64, (s b * w ("first_" ++ Q.key) (Q.hs.map e ++ [a, b])) ^ 2 ≤ r ^ 2) ∧ ∀ n, Input (Q.channel.top + 1) L n →
      ∑ a ∈ range 2, ∑ b ∈ range 64, (s b * ∑ j ∈ range 3, ∑ k ∈ range (Q.channel.top + 1), codeFinest.feature (n k) j * w Q.key (Q.hs.map e ++ [a, b, j, k])) ^ 2 ≤ r ^ 2 := by
  intro w s r
  have up (e : Env) (v : Var) (k) (q : v.name ≤ 10 ∨ 34 ≤ v.name ∨ v.name = 13 ∨ v.name = 14) : Q.hs.map (update e v k) = Q.hs.map e := map_update fun u m => by have := hs u m; omega
  have key := reach_root (width := Q.channel.top + 1) (n := Q.often) (r := r) (s := fun x => s (x % 64)) (f := fun x => if Q.first then w ("first_" ++ Q.key) (Q.hs.map e ++ [x / 64, x % 64]) else 0)
    (y := fun x j k => gauged gaugeFinest (fun l => w Q.key (Q.hs.map e ++ x / 64 :: x % 64 :: l)) j k)
    (root := fun x k => ∑ j ∈ range 6, 128 ^ j * W ⟨.cell, i, Q.key ++ "/root"⟩ (j :: (Q.hs.map e ++ [x / 64, x % 64, k / 64, k % 64])) - 2 ^ 40) fun a ha b hb => by
      have E := (((he.update (v := Q.p) (i := a / 64) (by simp [p]; omega)).update (v := Q.c) (i := a % 64) (by simp [c]; omega)).update (v := pB) (i := b / 64) (by simp; omega)).update (v := cB) (i := b % 64) (by simp; omega)
      have u := h _ (.head _) _ E; have v := h _ (.tail _ (.head _)) _ E
      have eye := hW.datum (vs := [Q.p, Q.c, pB, cB]) E (by rw [p, c]; exact .tail _ (.head _))
      simp only [atMost, rest, Ex.val_sub, Ex.val_mul, eye, ht, mul_one] at u v
      rw [sum_congr (s₁ := range 3) rfl fun j m => sum_congr rfl fun k m' => by
        rw [← y _ (by omega) _ (by omega) j (mem_range.1 m) k (Nat.le_of_lt_succ (mem_range.1 m')), ← y _ (by omega) _ (by omega) j (mem_range.1 m) k (Nat.le_of_lt_succ (mem_range.1 m'))]]
      rw [halves_sum fun x z => (∑ j ∈ range 6, 128 ^ j * W _ (j :: (Q.hs.map e ++ [a / 64, a % 64, x, z])) - 2 ^ 40) * (∑ j ∈ range 6, 128 ^ j * W _ (j :: (Q.hs.map e ++ [b / 64, b % 64, x, z])) - 2 ^ 40),
        if_congr (show a = b ↔ a / 64 = b / 64 ∧ a % 64 = b % 64 by omega) rfl rfl, abs_le]
      cases f : Q.first <;> simp [p, c, d, up, reach, root, f] at u v <;> simp only [r, s, w, if_true, Bool.false_eq_true, if_false, Int.reducePow] <;> split_ifs at u v ⊢ <;> constructor <;> linarith
  refine ⟨fun f => by simpa only [f, if_true, halves_sum fun a b => (s b * w ("first_" ++ Q.key) (Q.hs.map e ++ [a, b])) ^ 2] using key.1, fun n hn => ?_⟩
  obtain ⟨m, g⟩ : ∃ m, Gauges codeFinest gaugeFinest 9770 m := ⟨_, finest_gauges⟩
  have q (k) (hk : k ∈ range (Q.channel.top + 1)) := by
    have := hn.1 k (mem_range.1 hk); have q := g.2 (n k).toNat (by omega)
    rw [Int.toNat_of_nonneg this.1] at q; exact q
  have t := key.2 (fun j k => m (n k) j) often
  rw [halves_sum fun a b => (s b * ∑ j ∈ range 3, ∑ k ∈ range (Q.channel.top + 1), m (n k) j * gauged gaugeFinest (fun l => w Q.key (Q.hs.map e ++ a :: b :: l)) j k) ^ 2,
    sum_congr rfl fun a _ => sum_congr (g := fun b => 65536 ^ 2 * (s b * ∑ j ∈ range 3, ∑ k ∈ range (Q.channel.top + 1), codeFinest.feature (n k) j * w Q.key (Q.hs.map e ++ [a, b, j, k])) ^ 2) rfl fun b _ => by
      rw [← mul_pow, mul_left_comm, sum_comm, sum_comm (s := range 3), mul_sum _ _ 65536]
      refine congrArg (fun x => (s b * x) ^ 2) (sum_congr rfl fun k hk => ?_)
      have := (q k hk).1
      simp only [gauged, show codeFinest.length = 3 from rfl, show gaugeFinest.length = 3 from rfl, sum_range_succ, sum_range_zero] at this ⊢
      linear_combination -(w Q.key (Q.hs.map e ++ [a, b, 0, k]) * this 0 (by omega) + w Q.key (Q.hs.map e ++ [a, b, 1, k]) * this 1 (by omega) + w Q.key (Q.hs.map e ++ [a, b, 2, k]) * this 2 (by omega))] at t
  have M : ∑ j ∈ range 3, ∑ k ∈ range (Q.channel.top + 1), m (n k) j ^ 2 ≤ 4096 * (Q.often * 2 ^ 20) := by
    rw [sum_comm]; refine (sum_le_sum fun k hk => (q k hk).2).trans ?_
    have := hn.2
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; linarith
  simp only [← mul_sum] at t
  have := mul_le_mul_of_nonneg_left M (sq_nonneg r)
  exact le_of_mul_le_mul_left (a := (Q.often : ℤ) * 65536 ^ 2) (by nlinarith) (by positivity)
end KL.Ints
