-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Parts.lean: lawful numbers pass the rules of the further kinds. -/
import KL.MemberBf16Plain
set_option exponentiation.threshold 900
namespace KL.Bf16.Mix.Sizes.Lawful
open Finset Function Spec Nemotron
open _root_.KL.Bf16.Whole (counted)
variable {S : Sizes} {Z : Frame} {N : ℕ → Layer} {n top i} {w : Tensors} (M : S.Lawful Z N n top) (f : ∀ i key l, Finite (N i key l))
  (own : ∀ i, ∀ key ∉ ["far", "heat", "turn_q", "turn_k"], w i key = limbs (N i key)) (hi : i < Z.layers)
include M f own hi
theorem scanned : (∀ q ∈ (S.scan.part Z).sets i, q.Holds w) ∧ Fills (KeyedAt i (S.scan.part Z).onceKeys) fun V => V.weights = w → (S.scan.once i).Hold V := by
  obtain ⟨⟨norm, all, low⟩, rate, sum⟩ := M.scan i hi
  refine ⟨List.forall_mem_map.2 fun q m => ?_, ?_⟩
  · have a : q.1 ∉ ["far", "heat", "turn_q", "turn_k"] ∧ (q.1 = "scan_numbers" → q.2 = each [number, piece]) := by clear * - m; revert q; simp [Scan.part, Scan.shapes, Scan.matrices, -Prod.forall, or_imp, forall_and]
    have o := own i _ a.1; simp only [Scan.part]; split_ifs with b c
    exacts [holds_limbs o (f _ _) (by simp) fun e _ => ⟨by simpa [abs_le, b] using (rate _).1, b ▸ (rate _).2⟩, a.2 c ▸ (c ▸ norm :).holds o (f _ _), holds_any o (f _ _)]
  choose ρ is using fun g h => Grid.four fun j => (rate [g, h, j]).2
  have le (g h) : -2 ^ 27 ≤ ρ g h ∧ ρ g h ≤ 2 ^ 27 := by
    have := abs_le.1 (is g h ▸ sum g h); constructor <;> rw [← Int.cast_le (R := ℚ)] <;> push_cast <;> linarith
  obtain ⟨t, ht, -, t1, t2⟩ := norm.sums; rw [ht] at all low
  generalize hm : S.scan.frame.width = m at all low t2
  have t0 : t 0 = 2 ^ 64 * m := by rw [← Int.cast_inj (α := ℚ)]; push_cast; linarith
  have t3 : t 0 ≤ 2 ^ 20 * t 1 := by rw [← Int.cast_le (R := ℚ)]; push_cast; linarith
  have big := lt_limbs (m * 2 ^ 84)
  have same (F : ℤ → ℤ) (e e' : Env) (h : ∀ v ∈ S.scan.heads', e v = e' v) : F (ρ (e S.scan.group) (e S.scan.member)) = F (ρ (e' S.scan.group) (e' S.scan.member)) := by rw [h _ (.head _), h _ (.tail _ (.head _))]
  refine ((fill_norm (X := S.scan.near) (key := "scan_numbers") (y := N i "scan_numbers")).appendAt ((fill_mod "scan_rate/limbs0" _ 5 _ (same (· + 2 ^ 27)) fun e _ => by have := le (e S.scan.group) (e S.scan.member); omega).appendAt
    ((fill_mod "scan_rate/limbs1" _ 5 _ (same (2 ^ 27 - ·)) fun e _ => by have := le (e S.scan.group) (e S.scan.member); omega).appendAt
    (fill_mod "scan_numbers/limbs2" [S.scan.near.B.card, Scan.which] (((m * 2 ^ 84).size + 6) / 7) (fun e => if e Scan.which = 0 then t 0 else 2 ^ 20 * t 1 - t 0) (fun _ _ h => by rw [h Scan.which (by simp)])
      fun _ _ => by split <;> omega))) (by decide +kernel)).imp fun V ⟨p1, p2, p3, p4⟩ e => ?_
  subst e
  have a := numbers_limbs (own i "scan_numbers" (by simp)) (f _ _); have b := numbers_limbs (own i "scan_rate" (by simp)) (f _ _)
  have r (e) := pieces_is (ixs := each (S.scan.heads' ++ [piece])) (l := [e S.scan.group, e S.scan.member]) (e := e) (by simp) (b ▸ fun l => (rate l).2) (by simp [Scan.heads']) (b ▸ is ..)
  have u (e k) := pieces_is (ixs := each [number, piece]) (l := [k]) (e := update e number k) (by simp) (a ▸ fun l => (norm.1 l).2) (by simp) (a ▸ ht k)
  unfold Scan.once; dsimp only; rw [hm]
  refine .all (List.forall_mem_cons.2 ⟨p1 norm a, List.forall_mem_cons.2 ⟨p2 _ fun e _ => (r e).add_right _, List.forall_mem_cons.2 ⟨p3 _ fun e _ => Ex.val_sub .. ▸ (r e).sub_left _, List.forall_mem_cons.2 ⟨p4 _ fun e he => ?_,
    List.forall_mem_singleton.2 fun e _ => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩⟩⟩⟩⟩)
  · have : e Scan.which ≤ 1 := he _
    rw [Ex.val_sum, show number.top + 1 = 2 from rfl, sum_range_succ, sum_range_one, Ex.val_mul, Ex.val_mul]
    refine (((u e 0).mul_left _).add ((u e 1).mul_left _)).trans (congrArg (· % prime) ?_)
    simp [Scan.is]; interval_cases e Scan.which <;> simp; ring
  · rw [Ex.val_sub, Ex.val_num, ← t0]; exact (pieces_is (l := [0]) (by simp) (a ▸ fun l => (norm.1 l).2) (by simp) (a ▸ ht 0)).symm.dvd
theorem picked (ok : S.experts.ok) : (∀ q ∈ (S.experts.part Z).sets i, q.Holds w) ∧ ∀ V : World, V.weights = w → (S.experts.once i).Hold V := by
  obtain ⟨⟨t0, t1⟩, gain, at'⟩ := M.picks i hi
  have most {x : ℚ} (g : Finite x) (l : x < 2 ^ 56) : x ≤ 2 ^ 56 - 1 := by
    obtain ⟨m, z, a, -, -, rfl⟩ := g
    rcases le_or_gt 0 z with h | h
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h; rw [zpow_natCast] at *; exact le_sub_iff_add_le.2 (by norm_cast at *)
    have : (2 : ℚ) ^ z ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two h.le
    have : (m : ℚ) ≤ 255 := by exact_mod_cast (abs_le.1 a).2
    nlinarith [show (0 : ℚ) < 2 ^ z by positivity]
  refine ⟨List.forall_mem_map.2 fun q m => ?_, fun V v e he => ⟨?_, nofun, nofun⟩⟩
  · have a : q.1 ∉ ["far", "heat", "turn_q", "turn_k"] ∧ (q.1 ∈ ["live", "scale", "lift"] → ∃ v, q.2 = each [v]) := by clear * - m; revert q; simp [Experts.part, Experts.shapes, -Prod.forall, or_imp, forall_and, each]
    have o := own i _ a.1; simp only [Experts.part, Experts.span]; split_ifs with b c; rotate_right; · exact holds_any o (f _ _)
    all_goals obtain ⟨v, u⟩ := a.2 (by simp [*]); rw [u]
    · exact holds_bit o (f _ _) fun e => by simp only [b, vals_each, List.map, (at' _).1, Bit]; split <;> simp
    refine holds_limbs o (f _ _) (by simp) fun e _ => ?_
    have g := gain q.1 (by simpa using c); have y : N i q.1 [e v] = N i q.1 [0] ∨ N i q.1 [e v] = 0 := by rcases c with c | c <;> rw [c]; exacts [by rw [(at' _).2.1]; split <;> simp, .inl (at' _).2.2]
    simp only [vals_each, List.map]; push_cast; rcases y with y | y <;> rw [y]; exacts [⟨⟨g.1, (most (f ..) g.2.1).trans (by norm_num)⟩, g.2.2⟩, ⟨by norm_num, 0, by simp⟩]
  subst v
  have is (key) (h : key ∉ ["far", "heat", "turn_q", "turn_k"]) := numbers_limbs (own i key h) (f _ _)
  have live (e) : (counted i "live" (each [Experts.turn]) 0).val V e ≡ if e Experts.turn < top i then 1 else 0 [ZMOD prime] := counted_if (by simp (disch := simp) only [is]; rw [vals_each]; exact (at' _).1)
  have all (c : ℕ → ℤ) : (Ex.sum Experts.turn ((Ex.upTo 32 fun j => .num (c j) * Ends.Model.is Experts.turn j) * counted i "live" (each [Experts.turn]) 0)).val V e ≡ ∑ j ∈ range 32, c j * if j < top i then 1 else 0 [ZMOD prime] :=
    Int.ModEq.sum fun j m => by rw [Ex.val_mul, show Ex.val V (.upTo ..) _ = c j by simp [show j < 32 from mem_range.1 m]]; exact ((live _).trans (by rw [update_self])).mul_left _
  have one : (Ex.sum Experts.turn (counted i "live" (each [Experts.turn]) 0)).val V e ≡ ∑ j ∈ range 32, if j < top i then 1 else 0 [ZMOD prime] := Int.ModEq.sum fun j _ => (live _).trans (by rw [update_self])
  obtain ⟨s, hs⟩ := (gain "scale" (by simp)).2.2; obtain ⟨l, hl⟩ := (gain "lift" (by simp)).2.2
  simp only [Experts.once, List.forall_mem_cons, Ex.val_sub]
  refine ⟨(((all _).trans (by rw [(odd_sum ..).1, sq])).trans (one.mul one).symm).symm.dvd, ((all _).trans ?_).symm.dvd, Int.ModEq.dvd ?_, Int.ModEq.dvd ?_, nofun⟩
  · rw [sum_eq_single_of_mem 0 (by simp) fun j _ z => by have : S.experts.chosen = S.chosen := rfl; split_ifs <;> omega, if_pos rfl, if_neg ok.1.1.not_ge, if_pos t0]; rfl
  · refine ((live e).mul (counted_is (n := s) (by simp) (by simp (disch := simp) only [is]; exact hs))).trans (counted_is (by simp) ?_).symm
    simp (disch := simp) only [is]; rw [vals_each]; refine (at' _).2.1.trans ?_; split <;> simp [hs]
  · exact (counted_is (n := l) (by simp) (by simp (disch := simp) only [is]; exact hl)).trans (counted_is (by simp) (by simp (disch := simp) only [is]; rw [vals_each]; exact (at' _).2.2.trans hl)).symm
omit hi in
theorem homed {V : World} (v : V.weights = w) : Rules.Hold { zero := (S.homes Z).flatMap (·.once) } V := fun e _ => by
  subst v
  have one {i j B} {other : Bool} {keys : List String} (k : ∀ key ∈ keys, key ∉ ["far", "heat", "turn_q", "turn_k"]) (h : (N 0 "all/tenants" [j] = 1 ↔ other) → ∀ key ∈ keys, N i key = 0) :
      ∀ a ∈ Home.once ⟨i, j, other, ((S.plan Z).shapes i).filter (·.1 ∈ keys), B⟩, prime ∣ a.val V e := List.forall_mem_map.2 fun q m => by
    replace m := of_decide_eq_true (List.mem_filter.1 m).2; rw [Ex.val_mul]
    by_cases c : N 0 "all/tenants" [j] = 1 ↔ other
    · simp [Home.read, show V ⟨.weight, i, q.1⟩ = 0 from (own i _ (k _ m)).trans (h c _ m ▸ limbs_zero)]
    have := counted_if (V := V) (e := e) (ixs := [.num j]) (p := N 0 "all/tenants" [j] = 1) (by rw [numbers_limbs (own 0 "all/tenants" (by simp)) (f _ _)]; rcases M.bits.1 [j] with u | u <;> simp [u])
    refine Dvd.dvd.mul_right ?_ _; cases other <;> simp at c <;> simp only [c, if_true, if_false] at this
    exacts [by rw [Home.vacant, if_neg (by simp), Ex.val_sub]; exact this.dvd, Int.modEq_zero_iff_dvd.1 this]
  refine ⟨List.forall_mem_flatMap.2 (List.forall_mem_flatMap.2 fun i m => ?_), nofun, nofun⟩
  obtain ⟨a, b⟩ := M.vacant i (List.mem_range.1 m)
  exact List.forall_mem_cons.2 ⟨one (by simp) fun c => by rwa [if_neg (by simpa using c)] at a, List.forall_mem_cons.2 ⟨one (by simp) fun c => by rwa [if_pos (by simpa using c)] at a,
    List.forall_mem_cons.2 ⟨one (by simp) fun c => by rwa [if_neg (by simpa using c)] at b, List.forall_mem_singleton.2 (one (by simp) fun c => by rwa [if_pos (by simpa using c)] at b)⟩⟩⟩
omit hi in
theorem narrowed {V : World} (v : V.weights = w) (live : ∀ j, V ⟨.cell, 0, "width/live"⟩ [0, j] = if j < n then 1 else 0) : Rules.Hold { zero := (S.plan Z).narrowed i } V := fun e _ => by
  subst v; refine ⟨?_, nofun, nofun⟩; unfold Plan.narrowed; dsimp only; split; swap; · nofun
  refine List.forall_mem_map.2 fun q m => ?_
  have a : q.1 ∈ ["scan_out", "latent_out", "shared_down"] ∧ ∃ l, q.2 = .on [Z.d] :: l := by clear * - m; revert q; simp [plan, Plan.parts, Scan.part, Experts.part, each, -Prod.forall, or_imp, forall_and]
  obtain ⟨a, l, b⟩ := a; rw [Ex.val_mul]
  by_cases y : e Z.d < n; · simp [Frame.live, live, plan, y]
  refine (counted_zero le_rfl ?_).mul_left _
  rw [numbers_limbs (own i _ (by revert a; simp +contextual [or_imp])) (f _ _), b]; simpa using M.narrow ‹_› i _ a _ _ (not_lt.1 y)
omit hi in
theorem kinds {V : World} (v : V.weights = w) : (Z.kindRules S.chosen).Hold V := fun e _ => by
  subst v; refine ⟨List.forall_mem_flatMap.2 fun i m => ?_, nofun, nofun⟩
  have hi := List.mem_range.1 m; obtain ⟨c, d⟩ := M.pinned i hi; have live p := ((M.picks i hi).2.2 p).1
  have is (i key) (h : key ∉ ["far", "heat", "turn_q", "turn_k"]) := numbers_limbs (own i key h) (f _ _)
  simp only [Frame.kindPins, List.forall_mem_append]
  refine ⟨?_, ?_⟩ <;> split <;> first | refine List.forall_mem_singleton.2 ?_ | exact nofun
  · rw [Ex.val_sub]; exact (counted_is (n := 1) (by simp) (by simp (disch := simp) only [is]; exact (live (Z.pinAt i 2 - 1)).trans (by rw [if_pos (by omega)]; simp))).symm.dvd
  · exact counted_zero (by simp) (by simp (disch := simp) only [is]; exact (live (Z.pinAt i 3)).trans (if_neg (by omega)))
end KL.Bf16.Mix.Sizes.Lawful
