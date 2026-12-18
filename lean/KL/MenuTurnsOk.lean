-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuTurnsOk.lean: what the rules on tables of positions show. -/
import KL.MenuTidy
namespace KL.Menu
open Finset Function Spec Nemotron
open Ints (weight pow2)
open Llama (cA)
open Wide (yA apart keysApart)
variable {W : World} {e : Env}
theorem room_under {advice vs limbs a} (h : (room advice vs limbs a).Hold W) (hv : ∀ v ∈ vs, v.name ≠ 26) (he : Ok e) : ∃ x, 0 ≤ x ∧ x < 128 ^ limbs ∧ prime ∣ a.val W e - x := by
  have hk (k) (hk : k < limbs) : 0 ≤ W advice (k :: vs.map e) ∧ W advice (k :: vs.map e) ≤ 127 := by
    have := (h _ (he.update (v := Axis.limb limbs) (i := k) (by simp; omega))).within _ (.head _)
    simp only [vals_each, List.map_cons, update_self] at this
    rwa [List.map_congr_left fun v m => update_other (by simpa using hv v m)] at this
  refine ⟨∑ k ∈ range limbs, 128 ^ k * W advice (k :: vs.map e), sum_nonneg fun k m => mul_nonneg (by positivity) (hk k (mem_range.1 m)).1, ?_, by simpa using (h e he).zero _ (.head _)⟩
  generalize (fun k => W advice (k :: vs.map e)) = f at hk ⊢
  have all (n) (m : n ≤ limbs) : ∑ k ∈ range n, 128 ^ k * W advice (k :: vs.map e) < 128 ^ n := by
    induction n with
    | zero => simp
    | succ n ih => have := ih (by omega); have := mul_le_mul_of_nonneg_left (hk n m).2 (show (0 : ℤ) ≤ 128 ^ n by positivity); rw [sum_range_succ, pow_succ]; omega
  exact all _ le_rfl
abbrev pairAt (W : World) (e : Env) (a : Ex × Ex) : ℤ × ℤ := (a.1.val W e, a.2.val W e)
abbrev Small (k : ℤ) (x : ℤ × ℤ) : Prop := |x.1| ≤ k ∧ |x.2| ≤ k
theorem spun_ok {h ps key us n j a b c k} (H : ∀ q ∈ spun h ps key us n j a b c, (q.rules 0).Hold W) (hv : ∀ v ∈ us ++ ps, v.name ≠ 26) (he : Ok e) (hn : n = 7 ∧ j = 46 ∧ k = 2 ^ 50 ∨ n = 11 ∧ j = 77 ∧ k = 2 ^ 13)
    (ha : Small (2 ^ 50) (pairAt W e a)) (hb : Small (2 ^ 50) (pairAt W e b)) (hc : Small k (pairAt W e c)) : pairAt W e c = spin j (pairAt W e a) (pairAt W e b) := by
  obtain ⟨x, x0, x1, x2⟩ := room_under (H _ (.head _)) hv he
  obtain ⟨y, y0, y1, y2⟩ := room_under (H _ (.tail _ (.head _))) hv he
  have p1 := abs_le.1 (abs_mul_le ha.1 hb.1); have p2 := abs_le.1 (abs_mul_le ha.2 hb.2); have p3 := abs_le.1 (abs_mul_le ha.1 hb.2); have p4 := abs_le.1 (abs_mul_le ha.2 hb.1)
  have c1 := abs_le.1 hc.1; have c2 := abs_le.1 hc.2
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, pow2, Ex.val_num, spin, Ints.round, Prod.mk.injEq] at *
  rcases hn with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals simp only [Nat.reduceMul, Nat.reduceSub] at *
  all_goals have := zero_of_le x2 (by omega) (by omega); have := zero_of_le y2 (by omega) (by omega); omega
theorem val_ahead {k u v x} (h : k + e u ≤ v.top) (n : u.name ≠ v.name) : (ahead k u v x).val W e = x.val W (update e v (k + e u)) := by
  rw [ahead, Ex.val_sum, sum_eq_single (k + e u) (fun i _ m => by simp [Ex.val, n, m]) (by simp; omega)]; simp [Ex.val, n]
variable [Reach]
theorem turning_is {h ps l} (H : (turning h ps).Hold W) (ok : ps.Nodup ∧ ∀ v ∈ ps, v.name ∉ [2, 3, 26, 182, 183]) (hl : List.Forall₂ (· ≤ ·) l (tops ps))
    (T : ∀ t < 32 * Reach.spans, Small (2 ^ 13) (W.weights 0 (h ++ "words/cos") (t :: l), W.weights 0 (h ++ "words/sin") (t :: l))) :
    let x t := (W.weights 0 (h ++ "words/cos") (t :: l), W.weights 0 (h ++ "words/sin") (t :: l)); let a := W.weights 0 (h ++ "words/" ++ "span_" ++ "cos") ([0] ++ l)
    let z := (W.weights 0 (h ++ "words/" ++ "within_" ++ "cos") ([1] ++ l), W.weights 0 (h ++ "words/" ++ "within_" ++ "sin") ([1] ++ l))
    (z = 0 ∧ ∀ t < 32 * Reach.spans, x t = 0) ∨ (2 ^ 40 ≤ a ∧ a < 2 ^ 46) ∧ |z.1 ^ 2 + z.2 ^ 2 - 2 ^ 92| ≤ 2 ^ 48 ∧ ∀ t < 32 * Reach.spans, x t = turnAt a z t := by
  obtain ⟨e, he, rfl⟩ := exists_env ok.1 hl
  have up (e : Env) (v : Var) (i) (m : v.name ∈ [2, 3, 26, 182, 183] := by simp [pos]) : ps.map (update e v i) = ps.map e := List.map_congr_left fun u k => update_other fun z => ok.2 u k (z ▸ m)
  have sp : 2 ≤ Reach.spans := by rcases Reach.is with p | p <;> omega
  let P key (x : List ℕ) : ℤ × ℤ := (W.weights 0 (h ++ "words/" ++ key ++ "cos") (x ++ ps.map e), W.weights 0 (h ++ "words/" ++ key ++ "sin") (x ++ ps.map e))
  have at' (key ixs) {e'} (m : ps.map e' = ps.map e) : pairAt W e' (both' h ps key ixs) = P key (vals e' ixs) := by simp [both', P, m, World.weights, weight]
  have range (key) (us : List Var) (k : ℕ) (m : (key, us, k) ∈ [("within_", [pos], 47), ("step_", [], 47), ("span_", [anySpan], 46)]) {e'} (he' : Ok e') (u : ps.map e' = ps.map e) (n : (2 : ℤ) ^ k ≤ 2 ^ 50 := by norm_num) : Small (2 ^ 50) (P key (us.map e')) ∧ (P key (us.map e')).1 < 2 ^ k := by
    have r (k) (y : k ∈ ["cos", "sin"]) := (H.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, m, List.mem_map_of_mem y⟩)))) e' he').within _ (.head _)
    have a := r _ (.head _); have b := r _ (.tail _ (.head _))
    simp only [vals_each, List.map_append, u] at a b
    exact ⟨⟨abs_le.2 ⟨(neg_le_neg n).trans a.1, a.2.trans (by omega)⟩, abs_le.2 ⟨(neg_le_neg n).trans b.1, b.2.trans (by omega)⟩⟩, a.2.trans_lt (by omega)⟩
  have rB (u) (m : u ≤ 31) : Small (2 ^ 50) (P "within_" [u]) := by simpa using (range _ _ _ (.head _) (he.update (v := pos) m) (up ..)).1
  have rS : Small (2 ^ 50) (P "step_" []) := (range _ _ _ (.tail _ (.head _)) he rfl).1
  have rA' (s) (m : s < Reach.spans) : Small (2 ^ 50) (P "span_" [s]) ∧ (P "span_" [s]).1 < 2 ^ 46 := by simpa using range _ _ _ (.tail _ (.tail _ (.head _))) (he.update (v := anySpan) (i := s) (by simp; omega)) (up ..)
  have rA s m := (rA' s m).1
  have R : ∀ q ∈ turnRooms h ps, (q.rules 0).Hold W := fun q m => H.of_all (.tail _ (List.mem_append_right _ (List.mem_map_of_mem m)))
  simp only [turnRooms, List.forall_mem_append, List.forall_mem_cons (a := Room.mk ..)] at R
  obtain ⟨⟨⟨⟨⟨r1, r2, -⟩, r3⟩, r4⟩, r5⟩, r6⟩ := R
  have no (us : List Var) (k : ∀ v ∈ us, v.name ≠ 26 := by simp [pos]) : ∀ v ∈ us ++ ps, v.name ≠ 26 := List.forall_mem_append.2 ⟨k, fun v m z => ok.2 v m (by simp [z])⟩
  have sB (u) (m : u < 31) : P "within_" [u + 1] = spin 46 (P "within_" [u]) (P "within_" [1]) := by
    have E := he.update (v := placeBefore) (Nat.le_of_lt_succ m)
    have x k := val_ahead (W := W) (e := update e placeBefore u) (k := 1) (u := placeBefore) (v := pos) (x := k) (by simp [pos]; omega) (by simp [pos])
    have y := at' "within_" [.on [pos]] (e' := update (update e placeBefore u) pos (1 + u)) ((up ..).trans (up ..))
    have c : pairAt W (update e placeBefore u) (ahead 1 placeBefore pos (both' h ps "within_" [.on [pos]]).1, ahead 1 placeBefore pos (both' h ps "within_" [.on [pos]]).2) = P "within_" [u + 1] := by
      rw [pairAt, x, x]; simpa [add_comm] using y
    have := spun_ok r3 (no _) E (.inl ⟨rfl, rfl, rfl⟩) (by rw [at' _ _ (up ..)]; simpa using rB u m.le) (by rw [at' _ _ (up ..)]; exact rB 1 (by omega)) (c ▸ rB _ m)
    rw [c, at' _ _ (up ..), at' _ _ (up ..)] at this; simpa using this
  have sS : P "step_" [] = spin 46 (P "within_" [31]) (P "within_" [1]) := by
    have := spun_ok r4 (no _) he (.inl ⟨rfl, rfl, rfl⟩) (by rw [at' _ _ rfl]; exact rB _ le_rfl) (by rw [at' _ _ rfl]; exact rB 1 (by omega)) (by rw [at' _ _ rfl]; exact rS)
    rwa [at' _ _ rfl, at' _ _ rfl, at' _ _ rfl] at this
  have sA (s) (m : s + 1 < Reach.spans) : P "span_" [s + 1] = spin 46 (P "span_" [s]) (P "step_" []) := by
    have E := he.update (v := spanBefore) (i := s) (by simp; omega)
    have x k := val_ahead (W := W) (e := update e spanBefore s) (k := 1) (u := spanBefore) (v := anySpan) (x := k) (by simp; omega) (by simp)
    have y := at' "span_" [.on [anySpan]] (e' := update (update e spanBefore s) anySpan (1 + s)) ((up ..).trans (up ..))
    have c : pairAt W (update e spanBefore s) (ahead 1 spanBefore anySpan (both' h ps "span_" [.on [anySpan]]).1, ahead 1 spanBefore anySpan (both' h ps "span_" [.on [anySpan]]).2) = P "span_" [s + 1] := by
      rw [pairAt, x, x]; simpa [add_comm] using y
    have := spun_ok r5 (no _) E (.inl ⟨rfl, rfl, rfl⟩) (by rw [at' _ _ (up ..)]; simpa using rA s (by omega)) (by rw [at' _ _ (up ..)]; exact rS) (c ▸ rA _ m)
    rw [c, at' _ _ (up ..), at' _ _ (up ..)] at this; simpa using this
  have sT (t) (m : t < 32 * Reach.spans) : (W.weights 0 (h ++ "words/cos") (t :: ps.map e), W.weights 0 (h ++ "words/sin") (t :: ps.map e)) = spin 77 (P "span_" [t / 32]) (P "within_" [t % 32]) := by
    have E := (he.update (v := anySpan) (i := t / 32) (by simp; omega)).update (v := pos) (i := t % 32) (by simp [pos]; omega)
    have u := (up (update e anySpan (t / 32)) pos (t % 32)).trans (up ..)
    have c : pairAt W (update (update e anySpan (t / 32)) pos (t % 32)) (both' h ps "" [.on [anySpan, pos]]) = (W.weights 0 (h ++ "words/cos") (t :: ps.map e), W.weights 0 (h ++ "words/sin") (t :: ps.map e)) := by
      rw [at' _ _ u]; simp [P, Ix.val, pos, Nat.div_add_mod, String.append_assoc]
    have := spun_ok r6 (no _) E (.inr ⟨rfl, rfl, rfl⟩) (by rw [at' _ _ u]; simpa [pos] using rA (t / 32) (by omega)) (by rw [at' _ _ u]; simpa using rB (t % 32) (by omega)) (c ▸ T t m)
    rw [c, at' _ _ u, at' _ _ u] at this; simpa [pos] using this
  have z := (H.of_all (.head _) e he).zero
  have b := at' "within_" [.num 0] rfl; have a := at' "span_" [.num 0] rfl; have o := at' "within_" [.num 1] rfl
  obtain ⟨x, x0, x1, x2⟩ := room_under r1 (no []) he
  obtain ⟨y, y0, y1, y2⟩ := room_under r2 (no []) he
  dsimp only at x1 y1
  simp only [List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, pow2, Ex.val_num, Prod.ext_iff, vals_cons, vals_nil, Ix.val_num] at z a b o x2 y2
  rw [a.2, b.1, b.2] at z; rw [a.1, b.1] at x2; rw [o.1, o.2, b.1] at y2
  have b0 := rB 0 (by omega); have a0 := rA 0 (by omega); have o0 := rB 1 (by omega)
  have b2 := zero_of_le z.2.1 (by have := abs_le.1 b0.2; omega) (by have := abs_le.1 b0.2; omega)
  have a2 := zero_of_le z.2.2.1 (by have := abs_le.1 a0.2; omega) (by have := abs_le.1 a0.2; omega)
  have b1 := zero_of_small z.1 ((abs_mul_le b0.1 (B := 2 ^ 51) (by have := abs_le.1 b0.1; rw [abs_le]; omega)).trans_lt (by rw [prime_val]; norm_num))
  refine (mul_eq_zero.1 b1).imp (fun b1 => ?_) fun b1 => show _ ∧ |(P "within_" [1]).1 ^ 2 + (P "within_" [1]).2 ^ 2 - _| ≤ _ ∧ ∀ t < _, _ = turnAt (P "span_" [0]).1 (P "within_" [1]) t from ⟨show _ ≤ (P "span_" [0]).1 ∧ (P "span_" [0]).1 < _ from ?_, ?_, fun t m => ?_⟩
  · have o : P "within_" [1] = 0 := (sB 0 (by omega)).trans (by simp [spin, Ints.round, b1, b2])
    refine ⟨o, fun t m => ?_⟩
    have : P "within_" [t % 32] = 0 := by
      rcases k : t % 32 with _ | u; · exact Prod.ext b1 b2
      rw [sB u (by omega), o]; simp [spin, Ints.round]
    refine (sT t m).trans ?_; rw [this]; simp [spin, Ints.round]
  · have := abs_le.1 a0.1; have := (rA' 0 (by omega)).2; have := zero_of_le x2 (by omega) (by omega); omega
  · have p := abs_le.1 (abs_mul_le o0.1 o0.1); have q := abs_le.1 (abs_mul_le o0.2 o0.2)
    rw [show (P "within_" [0]).1 = 2 ^ 46 by omega] at y2
    have := zero_of_le y2 (by omega) (by omega); rw [sq, sq, abs_le]; omega
  have pB (u) (m : u ≤ 31) : P "within_" [u] = powers (P "within_" [1]) u := by
    induction u with
    | zero => exact Prod.ext (by rw [powers]; omega) b2
    | succ u ih => rw [sB u m, powers, ← ih (by omega)]
  have pA (s) (m : s < Reach.spans) : P "span_" [s] = starts (P "span_" [0]).1 (P "within_" [1]) s := by
    induction s with
    | zero => exact Prod.ext rfl a2
    | succ s ih => rw [sA s m, starts, ← ih (by omega), powers, ← pB 31 le_rfl, sS]
  refine (sT t m).trans ?_; rw [turnAt, ← pA _ (by omega), ← pB _ (by omega)]
theorem turning_ok {h ps l} (H : (turning h ps).Hold W) (ok : ps.Nodup ∧ ∀ v ∈ ps, v.name ∉ [2, 3, 26, 182, 183]) (hl : List.Forall₂ (· ≤ ·) l (tops ps))
    (T : ∀ t < 32 * Reach.spans, Small (2 ^ 13) (W.weights 0 (h ++ "words/cos") (t :: l), W.weights 0 (h ++ "words/sin") (t :: l))) :
    Turns (32 * Reach.spans) fun t => (W.weights 0 (h ++ "words/cos") (t :: l), W.weights 0 (h ++ "words/sin") (t :: l)) := (turning_is H ok hl T).imp (·.2) (⟨_, _, ·⟩)
theorem windowed_ok {i L} (hL : 0 < L ∧ L ≤ 32 * Reach.spans) (small : ∀ n l, 2 * |W n l| < prime) (H : (windowed L i).Hold W) : Window L Reach.spans fun d e => W.weights i "wide/words/far" [d, e] := by
  have sp : 2 ≤ Reach.spans := by rcases Reach.is with p | p <;> omega
  let x d e := W.weights i "wide/words/far" [d, e]
  have two {a b : ℤ} (s : 2 * |a| < prime) (s' : 2 * |b| < prime) (h : prime ∣ a * (beyond - b)) : a = 0 ∨ b = beyond :=
    (Super.prime_prime.dvd_or_dvd h).imp (fun h => eq_of_small (by simpa using h) s (by simp)) fun h => eq_of_small (by simpa using h.neg_right) s' (by decide)
  have z e he := (H e he).zero
  simp only [windowed, List.forall_mem_cons] at z
  have one (d) (hd : d < Reach.spans) (e) (he : e < 64) : x d e = 0 ∨ x d e = beyond := two (small ..) (small ..) (by
    simpa [weight, x, World.weights] using (z _ ((ok_zero.update (v := apart Reach.spans) (i := d) (by simp; omega)).update (v := keysApart) (Nat.le_of_lt_succ he))).1)
  have next (d) (hd : d < Reach.spans) (e) (he : e < 63) : x d e = 0 ∨ x d (e + 1) = beyond := two (small ..) (small ..) (by
    have := (z _ ((ok_zero.update (v := apart Reach.spans) (i := d) (by simp; omega)).update (v := keyBefore) (Nat.le_of_lt_succ he))).2.1
    rw [Ex.val_mul, Ex.val_sub, val_ahead (by simp; omega) (by simp)] at this
    simpa [weight, add_comm 1, x, World.weights] using this)
  have same (d) (hd : d + 1 < Reach.spans) (u) (hu : u < 32) : x (d + 1) u = x d (32 + u) := eq_of_small (by
    have := (z _ ((ok_zero.update (v := spanBefore) (i := d) (by simp; omega)).update (v := keyLow) (Nat.le_of_lt_succ hu))).2.2.1
    rw [Ex.val_sub, val_ahead (by simp; omega) (by simp), val_ahead (by simp; omega) (by simp)] at this
    simpa [weight, add_comm 1, x, World.weights] using this) (small ..) (by rcases one d (by omega) (32 + u) (by omega) with k | k <;> rw [k] <;> decide)
  have zero : x ((L - 1) / 32) (32 + (L - 1) % 32) = 0 := eq_of_small (by simpa [weight, x, World.weights] using (z _ ok_zero).2.2.2.1) (small ..) (by simp)
  let g j := if j < 32 then x 0 j else x (j / 32 - 1) (32 + j % 32)
  have is (d) (hd : d < Reach.spans) (e) (he : e < 64) : x d e = g (32 * d + e) := by
    simp only [g]; split_ifs with c; · rw [show d = 0 by omega]; simp
    by_cases k : e < 32
    · obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      rw [same d hd e k]; congr 1 <;> omega
    congr 1 <;> omega
  have ne : beyond ≠ 0 := by decide
  obtain ⟨k, -, run⟩ := run_of (f := fun j => if g j = 0 then 1 else 0) (n := 32 * Reach.spans + 32) (fun j _ => by dsimp only; split_ifs <;> simp) fun j hj u => by
    obtain ⟨d, e, hd, he, rfl⟩ : ∃ d e, d < Reach.spans ∧ e < 63 ∧ j = 32 * d + e := if c : j / 32 < Reach.spans then ⟨j / 32, j % 32, c, by omega, by omega⟩ else ⟨Reach.spans - 1, 32 + j % 32, by omega, by omega, by omega⟩
    rw [add_assoc, ← is d hd _ (by omega)] at u; rw [← is d hd _ (by omega)]
    rcases next d hd e he with a | a <;> simp_all
  have := run (32 * ((L - 1) / 32) + (32 + (L - 1) % 32)) (by omega)
  rw [← is _ (by omega) _ (by omega), zero, if_pos rfl] at this
  refine ⟨k - 32, by split_ifs at this <;> omega, fun d hd e he => ?_⟩
  have r := run (32 * d + e) (by omega); rw [← is d hd e he] at r
  have := one d hd e he; show x d e = _
  split_ifs at * <;> omega
theorem positions_parts [Depth] (f : Depth.fixed) (h : positions.Hold W) : (Depth.ints → (turning "" [cA]).Hold W) ∧ (Depth.broad → (turning "wide/" broadPairs).Hold W ∧ ∀ i < layers, (windowed shortest (i + 1)).Hold W) := by
  rw [positions, if_pos f] at h
  exact ⟨fun u => h.of_all (List.mem_append_left _ (by rw [if_pos u]; exact .head _)), fun u => ⟨h.of_all (List.mem_append_right _ (by rw [if_pos u]; exact .head _)),
    fun i hi => h.of_all (List.mem_append_right _ (by rw [if_pos u]; exact .tail _ (List.mem_map_of_mem (f := fun i => windowed shortest (i + 1)) (List.mem_range.2 hi))))⟩⟩
omit [Reach] in
/-- **In a frame (made or far), tables in their ranges are in their families.** -/
theorem placed_of [Depth] {fs w} (f : Depth.fixed) (h : (common fs).Passes [] w) : letI := Depth.reach; (∀ t < 32 * Reach.spans, ∀ c < 64, (Depth.ints → Small (2 ^ 13) (w 0 "words/cos" [t, c], w 0 "words/sin" [t, c])) ∧
    (Depth.broad → ∀ a < 2, ∀ y < 2, Small (2 ^ 13) (w 0 "wide/words/cos" [t, a, y, c], w 0 "wide/words/sin" [t, a, y, c]))) → Placed w := by
  let _ := Depth.reach
  intro T
  obtain ⟨W, ⟨small, -⟩, rfl, h⟩ := h
  replace h := positions_parts f (h.of_all (.tail _ (List.mem_append_right _ (.head _))))
  exact ⟨fun u c hc => turning_ok (h := "") (l := [c]) (h.1 u) (by simp) (by simp; omega) fun t m => (T t m c hc).1 u,
    fun u a ha y hy c hc => turning_ok (h := "wide/") (l := [a, y, c]) (h.2 u).1 (by simp [Broad.angles, yA, cA]) (by simp; omega) fun t m => (T t m c hc).2 u a ha y hy,
    fun u i hi => windowed_ok ⟨by have := of_decide_eq_true f; unfold shortest; rcases Reach.is with p | p <;> omega, min_le_right ..⟩ small ((h.2 u).2 i hi)⟩
end KL.Menu
