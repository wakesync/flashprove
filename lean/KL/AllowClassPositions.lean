-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowClassPositions.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondHidden
import KL.MenuTurnsSome
/-! The implementation's rules on tables of positions are the plain condition's regular tables (KL/CondHidden). -/
namespace Allow.ClassPositions
open KL KL.Menu Finset Function KL.Spec KL.Nemotron
open KL.Ints (weight pow2)
open KL.Llama (cA)
open KL.Wide (yA apart keysApart)
open Conditions (TurnsEvenly HasRegularPositions roundedProduct pairOfTable)
variable {W : World} {e : Env}
def Inside (k : ℕ) (x : ℤ × ℤ) : Prop := (-2 ^ k ≤ x.1 ∧ x.1 < 2 ^ k) ∧ -2 ^ k ≤ x.2 ∧ x.2 < 2 ^ k
def Chain (n : ℕ) (P : String → List ℕ → ℤ × ℤ) : Prop :=
  ((∀ u < 32, Inside 47 (P "within_" [u])) ∧ Inside 47 (P "step_" []) ∧ ∀ s < n, Inside 46 (P "span_" [s])) ∧
  (((P "within_" [0]).1 * ((P "within_" [0]).1 - 2 ^ 46) = 0 ∧ (P "within_" [0]).2 = 0 ∧ (P "span_" [0]).2 = 0) ∧ (P "within_" [0]).1 ≤ 64 * (P "span_" [0]).1 ∧
    -2 ^ 48 ≤ (P "within_" [1]).1 * (P "within_" [1]).1 + (P "within_" [1]).2 * (P "within_" [1]).2 - (P "within_" [0]).1 * (P "within_" [0]).1 ∧
    (P "within_" [1]).1 * (P "within_" [1]).1 + (P "within_" [1]).2 * (P "within_" [1]).2 - (P "within_" [0]).1 * (P "within_" [0]).1 < 2 ^ 48) ∧
  (∀ u < 31, P "within_" [u + 1] = spin 46 (P "within_" [u]) (P "within_" [1])) ∧ P "step_" [] = spin 46 (P "within_" [31]) (P "within_" [1]) ∧
  (∀ s, s + 1 < n → P "span_" [s + 1] = spin 46 (P "span_" [s]) (P "step_" [])) ∧ ∀ s < n, ∀ u < 32, P "" [32 * s + u] = spin 77 (P "span_" [s]) (P "within_" [u])
theorem product_iff (k : ℕ) (a b c d x y : ℤ) : (⟨x, y⟩ : GaussianInt) = roundedProduct k ⟨a, b⟩ ⟨c, d⟩ ↔ (x, y) = spin k (a, b) (c, d) := by
  simp only [roundedProduct, spin, Zsqrtd.ext_iff, Prod.mk.injEq, Zsqrtd.re_mul, Zsqrtd.im_mul, Conditions.rounded, Ints.round]
  rw [show a * c + -1 * b * d = a * c - b * d by ring]
theorem start_iff (x y : ℤ) : ((⟨x, y⟩ : GaussianInt) = 0 ∨ (⟨x, y⟩ : GaussianInt) = 2 ^ 46) ↔ x * (x - 2 ^ 46) = 0 ∧ y = 0 := by
  rw [show (2 ^ 46 : GaussianInt) = ⟨2 ^ 46, 0⟩ by decide +kernel]
  simp only [Zsqrtd.ext_iff, Zsqrtd.re_zero, Zsqrtd.im_zero, mul_eq_zero, sub_eq_zero]; tauto
theorem evenly_iff (w : Tensors) (h : String) (l : List ℕ) (n : ℕ) : TurnsEvenly w (h ++ "words/") l (32 * n) ↔ Chain n fun key x => Menu.pairOf h w key (x ++ l) := by
  simp only [TurnsEvenly, Chain, Inside, pairOfTable, Menu.pairOf, product_iff, start_iff, Nat.mul_div_cancel_left n (show 0 < 32 by omega), Set.mem_Ico, Zsqrtd.norm_def, List.cons_append, List.nil_append,
    String.append_empty, Nat.lt_sub_iff_add_lt]
  refine and_congr_right' (and_congr_left' ?_)
  refine ⟨fun ⟨⟨a, b⟩, c, d, f⟩ => ⟨⟨a, b, c⟩, d, ?_⟩, fun ⟨⟨a, b, c⟩, d, f⟩ => ⟨⟨a, b⟩, c, d, ?_⟩⟩
  all_goals simp only [b] at f ⊢; constructor <;> linarith [f.1, f.2]
variable [Reach]
theorem chain_of {h ps l} (H : (turning h ps).Hold W) (ok : ps.Nodup ∧ ∀ v ∈ ps, v.name ∉ [2, 3, 26, 182, 183]) (hl : List.Forall₂ (· ≤ ·) l (tops ps))
    (T : ∀ t < 32 * Reach.spans, Small (2 ^ 13) (W.weights 0 (h ++ "words/cos") (t :: l), W.weights 0 (h ++ "words/sin") (t :: l))) :
    Chain Reach.spans fun key x => Menu.pairOf h W.weights key (x ++ l) := by
  obtain ⟨e, he, rfl⟩ := exists_env ok.1 hl
  have up (e : Env) (v : Var) (i) (m : v.name ∈ [2, 3, 26, 182, 183] := by simp [pos]) : ps.map (update e v i) = ps.map e := List.map_congr_left fun u k => update_other fun z => ok.2 u k (z ▸ m)
  have sp : 2 ≤ Reach.spans := by rcases Reach.is with p | p <;> omega
  let P key (x : List ℕ) : ℤ × ℤ := (W.weights 0 (h ++ "words/" ++ key ++ "cos") (x ++ ps.map e), W.weights 0 (h ++ "words/" ++ key ++ "sin") (x ++ ps.map e))
  have at' (key ixs) {e'} (m : ps.map e' = ps.map e) : pairAt W e' (both' h ps key ixs) = P key (vals e' ixs) := by simp [both', P, m, World.weights, weight]
  have range (key) (us : List Var) (k : ℕ) (m : (key, us, k) ∈ [("within_", [pos], 47), ("step_", [], 47), ("span_", [anySpan], 46)]) {e'} (he' : Ok e') (u : ps.map e' = ps.map e) (n : (2 : ℤ) ^ k ≤ 2 ^ 50 := by norm_num) : Small (2 ^ 50) (P key (us.map e')) ∧ Inside k (P key (us.map e')) := by
    have r (k) (y : k ∈ ["cos", "sin"]) := (H.of_all (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨_, m, List.mem_map_of_mem y⟩)))) e' he').within _ (.head _)
    have a := r _ (.head _); have b := r _ (.tail _ (.head _))
    simp only [vals_each, List.map_append, u] at a b
    exact ⟨⟨abs_le.2 ⟨(neg_le_neg n).trans a.1, a.2.trans (by omega)⟩, abs_le.2 ⟨(neg_le_neg n).trans b.1, b.2.trans (by omega)⟩⟩, ⟨a.1, a.2.trans_lt (by omega)⟩, b.1, b.2.trans_lt (by omega)⟩
  have rB' (u) (m : u ≤ 31) : Small (2 ^ 50) (P "within_" [u]) ∧ Inside 47 (P "within_" [u]) := by simpa using range _ _ _ (.head _) (he.update (v := pos) m) (up ..)
  have rB u m := (rB' u m).1
  have rS : Small (2 ^ 50) (P "step_" []) := (range _ _ _ (.tail _ (.head _)) he rfl).1
  have rA' (s) (m : s < Reach.spans) : Small (2 ^ 50) (P "span_" [s]) ∧ Inside 46 (P "span_" [s]) := by simpa using range _ _ _ (.tail _ (.tail _ (.head _))) (he.update (v := anySpan) (i := s) (by simp; omega)) (up ..)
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
  have := abs_le.1 a0.1; have := abs_le.1 b0.1; have p := abs_le.1 (abs_mul_le o0.1 o0.1); have q := abs_le.1 (abs_mul_le o0.2 o0.2); have r := abs_le.1 (abs_mul_le b0.1 b0.1)
  have := zero_of_le x2 (by omega) (by omega); have := zero_of_le y2 (by omega) (by omega)
  refine ⟨⟨fun u m => (rB' u (by omega)).2, (range _ _ _ (.tail _ (.head _)) he rfl).2, fun s m => (rA' s m).2⟩, ⟨⟨b1, b2, a2⟩, show (P "within_" [0]).1 ≤ 64 * (P "span_" [0]).1 by omega,
    show let z := P "within_" [1]; let b := (P "within_" [0]).1; -2 ^ 48 ≤ z.1 * z.1 + z.2 * z.2 - b * b ∧ z.1 * z.1 + z.2 * z.2 - b * b < 2 ^ 48 by dsimp only; omega⟩, sB, sS, sA, fun s m u k => ?_⟩
  have := sT (32 * s + u) (by omega)
  rw [show (32 * s + u) / 32 = s by omega, show (32 * s + u) % 32 = u by omega] at this
  simpa [P, Menu.pairOf, String.append_assoc] using this
theorem chain_fits {h ps} (ok : ∀ v ∈ ps, v.name ∉ [2, 3, 26, 182, 183]) (k : ∀ l, List.Forall₂ (· ≤ ·) l (tops ps) → Chain Reach.spans fun key x => Menu.pairOf h W.weights key (x ++ l)) (he : Ok e) :
    (∀ q ∈ turnRooms h ps, 0 ≤ q.a.val W e ∧ q.a.val W e < 128 ^ q.limbs) ∧ (∀ r ∈ turnRanges h ps, (r.rules 0).At W e) ∧
      let B := both' h ps "within_" [.num 0]; ∀ a ∈ [B.1 * (B.1 - pow2 46), B.2, (both' h ps "span_" [.num 0]).2], a.val W e = 0 := by
  obtain ⟨⟨rB, rS, rA⟩, ⟨zero, loud, unit⟩, sB, sS, sA, sT⟩ := k _ (Ok.tops he ps)
  generalize hP : (fun key x => Menu.pairOf h W.weights key (x ++ ps.map e)) = P at *
  have a46 := (rA 0 (by rcases Reach.is with p | p <;> omega)).1.2; have b47 := (rB 0 (by omega)).1.1
  have up (v : Var) (i) (m : v.name ∈ [2, 3, 26, 182, 183] := by simp [pos]) : ps.map (update e v i) = ps.map e := List.map_congr_left fun u k => update_other fun z => ok u k (z ▸ m)
  have sp : 2 ≤ Reach.spans ∧ Reach.spans ≤ 256 := by rcases Reach.is with p | p <;> omega
  have at' (key ixs) {e'} (m : ps.map e' = ps.map e) : pairAt W e' (both' h ps key ixs) = P key (vals e' ixs) := by simp [← hP, both', m, World.weights, weight]
  have b (u) (m : u ≤ 31) : pairAt W e (both' h ps "within_" [.num u]) = P "within_" [u] := at' _ _ rfl
  have a0 : pairAt W e (both' h ps "span_" [.num 0]) = P "span_" [0] := at' _ _ rfl
  have st : pairAt W e (both' h ps "step_" []) = P "step_" [] := at' _ _ rfl
  have p : e pos ≤ 31 := he _; have s : e anySpan < Reach.spans := by have := he anySpan; simp at this; omega
  have bp : pairAt W e (both' h ps "within_" [.on [pos]]) = P "within_" [e pos] := (at' _ _ rfl).trans (by simp)
  have as : pairAt W e (both' h ps "span_" [.on [anySpan]]) = P "span_" [e anySpan] := (at' _ _ rfl).trans (by simp)
  have b0 := Prod.ext_iff.1 (b 0 (by omega)); have b1 := Prod.ext_iff.1 (b 1 (by omega)); replace a0 := Prod.ext_iff.1 a0; dsimp only at a0 b0 b1
  refine ⟨?_, ?_, by simp only [List.forall_mem_cons, Ex.val_mul, Ex.val_sub, pow2, Ex.val_num, b0, a0]; exact ⟨zero.1, zero.2.1, zero.2.2, nofun⟩⟩
  · simp only [turnRooms, List.forall_mem_append, List.forall_mem_cons (a := Room.mk ..), Ex.val_add, Ex.val_mul, Ex.val_sub, pow2, Ex.val_num, a0, b0, b1]
    refine ⟨⟨⟨⟨⟨by omega, by omega, nofun⟩, spun_fits (.inl ⟨rfl, rfl⟩) ?_⟩, spun_fits (.inl ⟨rfl, rfl⟩) (by rw [st, b 31 le_rfl, b 1 (by omega), sS])⟩, spun_fits (.inl ⟨rfl, rfl⟩) ?_⟩, spun_fits (.inr ⟨rfl, rfl⟩) ?_⟩
    · have m : e placeBefore ≤ 30 := he _
      rw [b 1 (by omega), at' "within_" [.on [placeBefore]] rfl, pairAt, val_ahead (by simp [pos]; omega) (by simp [pos]), val_ahead (by simp [pos]; omega) (by simp [pos])]
      exact (at' "within_" [.on [pos]] (up ..)).trans (by simpa [add_comm 1] using sB _ (Nat.lt_succ_of_le m))
    · have m : e spanBefore + 1 < Reach.spans := by have := he spanBefore; simp at this; omega
      rw [st, at' "span_" [.on [spanBefore]] rfl, pairAt, val_ahead (by simp; omega) (by simp), val_ahead (by simp; omega) (by simp)]
      exact (at' "span_" [.on [anySpan]] (up ..)).trans (by simpa [add_comm 1] using sA _ m)
    rw [as, bp, ← sT _ s _ (by omega), at' _ _ rfl]; simp [Ix.val, pos]
  have x := rB _ (Nat.lt_succ_of_le p); have y := rS; have z := rA _ s
  rw [← bp] at x; rw [← st] at y; rw [← as] at z
  simp only [Inside, both', weight, Ex.val_leaf, abs_le, vals_each, vals_cons, Ix.val_one, List.cons_append, List.nil_append] at x y z
  simp only [turnRanges, List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append, List.nil_append, List.forall_mem_cons, Range.rules, if_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> exact ⟨nofun, nofun, List.forall_mem_singleton.2 (by simp only [vals_each, List.map]; omega)⟩
theorem window_to {i L n} (hL : 0 < L ∧ L ≤ 32 * Reach.spans) (le : L ≤ n) (h : ∀ d < Reach.spans, ∀ e < 64, W.weights i "wide/words/far" [d, e] = if 32 + n ≤ 32 * d + e then beyond else 0) : (windowed L i).Hold W := fun e he => by
  have sp : 2 ≤ Reach.spans := by rcases Reach.is with p | p <;> omega
  have d : e (apart Reach.spans) < Reach.spans := by have := he (apart Reach.spans); simp at this; omega
  have k : e keysApart < 64 := Nat.lt_succ_of_le (he _); have b : e keyBefore ≤ 62 := he _; have lo : e keyLow ≤ 31 := he _
  have s : e spanBefore + 1 < Reach.spans := by have := he spanBefore; simp at this; omega
  simp only [World.weights] at h
  refine ⟨?_, nofun, nofun⟩
  suffices ∀ a ∈ _, Ex.val W a e = 0 from fun a m => by rw [this a m]; exact dvd_zero _
  simp only [windowed, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, nofun⟩
  · simp +contextual [weight, h _ d _ k]
  · rw [Ex.val_mul, Ex.val_sub, val_ahead (by simp; omega) (by simp)]
    simp [weight, h _ d _ (show e keyBefore < 64 by omega), h _ d _ (show 1 + e keyBefore < 64 by omega)]; omega
  · rw [Ex.val_sub, val_ahead (by simp; omega) (by simp), val_ahead (by simp; omega) (by simp)]
    simp [weight, h _ (show 1 + e spanBefore < _ by omega) _ (show e keyLow < 64 by omega), h _ (show e spanBefore < _ by omega) _ (show 32 + e keyLow < 64 by omega)]
    split_ifs <;> omega
  · simp [weight, h ((L - 1) / 32) (by omega) (32 + (L - 1) % 32) (by omega)]; omega
variable [Depth]
abbrev Regular (w : Tensors) : Prop := HasRegularPositions Depth.ints (Depth.broad ∨ Depth.far) Depth.broad layers w (32 * Reach.spans) Depth.least
def posRooms : List Room := (if Depth.ints then turnRooms "" [cA] else []) ++ if Depth.broad ∨ Depth.far then turnRooms "wide/" broadPairs else []
def Tabled (w : Tensors) : Prop := ∀ t < 32 * Reach.spans, ∀ c < 64, (Depth.ints → Small (2 ^ 13) (w 0 "words/cos" [t, c], w 0 "words/sin" [t, c])) ∧
  (Depth.broad ∨ Depth.far → ∀ a < 2, ∀ y < 2, Small (2 ^ 13) (w 0 "wide/words/cos" [t, a, y, c], w 0 "wide/words/sin" [t, a, y, c]))
theorem shortest_ok (f : Depth.fixed) : 0 < shortest ∧ shortest ≤ 32 * Reach.spans := ⟨by have := of_decide_eq_true f; unfold shortest; rcases Reach.is with p | p <;> omega, min_le_right ..⟩
theorem positions_iff (f : Depth.fixed) : positions.Hold W ↔ (Depth.ints → (turning "" [cA]).Hold W) ∧ (Depth.broad ∨ Depth.far → (turning "wide/" broadPairs).Hold W) ∧ (Depth.broad → ∀ i < layers, (windowed shortest (i + 1)).Hold W) := by
  rw [positions, if_pos f, show ∀ l, (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W from fun _ => ⟨fun h _ => h.of_all, .all⟩]
  cases Depth.ints <;> cases Depth.broad <;> cases Depth.far <;> simp
theorem regular_of (f : Depth.fixed) (small : ∀ n l, 2 * |W n l| < prime) (h : positions.Hold W) (T : Tabled W.weights) : Regular W.weights := by
  rw [positions_iff f] at h
  refine ⟨fun c hc => ⟨fun y => (evenly_iff _ "" _ _).2 (chain_of (h := "") (l := [c]) (h.1 y) (by simp) (by simp; omega) fun t m => (T t m c hc).1 y), fun z a ha y hy =>
    (evenly_iff _ "wide/" _ _).2 (chain_of (h := "wide/") (l := [a, y, c]) (h.2.1 z) (by simp [Broad.angles, yA, cA]) (by simp; omega) fun t m => (T t m c hc).2 z a ha y hy)⟩, fun z i hi => ?_⟩
  obtain ⟨k, le, is⟩ := windowed_ok (shortest_ok f) small (h.2.2 z i hi)
  exact ⟨k, le, fun a ha => is a (by omega)⟩
theorem both_fit (k : Regular W.weights) (he : Ok e) {h ps} (m : Depth.ints ∧ h = "" ∧ ps = [cA] ∨ (Depth.broad ∨ Depth.far) ∧ h = "wide/" ∧ ps = broadPairs) :
    (∀ q ∈ turnRooms h ps, 0 ≤ q.a.val W e ∧ q.a.val W e < 128 ^ q.limbs) ∧ (∀ r ∈ turnRanges h ps, (r.rules 0).At W e) ∧
      let B := both' h ps "within_" [.num 0]; ∀ a ∈ [B.1 * (B.1 - pow2 46), B.2, (both' h ps "span_" [.num 0]).2], a.val W e = 0 := by
  obtain ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ := m
  · exact chain_fits (by simp) (fun l hl => match l, hl with | [c], .cons a .nil => (evenly_iff _ "" _ _).1 ((k.1 c (Nat.lt_succ_of_le a)).1 z)) he
  · exact chain_fits (by simp [Broad.angles, yA, cA]) (fun l hl => match l, hl with
      | [a, y, c], .cons p (.cons q (.cons r .nil)) => (evenly_iff _ "wide/" _ _).1 ((k.1 c (Nat.lt_succ_of_le r)).2 z a (Nat.lt_succ_of_le p) y (Nat.lt_succ_of_le q))) he
theorem regular_fit (k : Regular W.weights) : ∀ q ∈ posRooms, ∀ e, Ok e → 0 ≤ q.a.val W e ∧ q.a.val W e < 128 ^ q.limbs := fun q m e he =>
  (List.mem_append.1 m).elim (fun m => have m := List.mem_ite_nil_right.1 m; (both_fit k he (.inl ⟨m.1, rfl, rfl⟩)).1 q m.2) fun m => have m := List.mem_ite_nil_right.1 m; (both_fit k he (.inr ⟨m.1, rfl, rfl⟩)).1 q m.2
theorem regular_to (f : Depth.fixed) (k : Regular W.weights) (R : ∀ q ∈ posRooms, (q.rules 0).Hold W) : positions.Hold W := by
  have one (h ps) (m) (s : turnRooms h ps ⊆ posRooms) : (turning h ps).Hold W :=
    .all (List.forall_mem_cons.2 ⟨fun e he => ⟨fun a u => by rw [(both_fit k he m).2.2 a u]; exact dvd_zero _, nofun, nofun⟩,
      List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun r u e he => (both_fit k he m).2.1 r u, List.forall_mem_map.2 fun q u => R q (s u)⟩⟩)
  refine (positions_iff f).2 ⟨fun y => one _ _ (.inl ⟨y, rfl, rfl⟩) fun _ u => List.mem_append_left _ (by rwa [if_pos y]), fun y => one _ _ (.inr ⟨y, rfl, rfl⟩) fun _ u => List.mem_append_right _ (by rwa [if_pos y]), fun y i hi => ?_⟩
  obtain ⟨m, le, is⟩ := k.2 y i hi
  exact window_to (shortest_ok f) le fun d hd => is d (by omega)
end Allow.ClassPositions
