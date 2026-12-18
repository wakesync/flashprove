-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachJoinOk.lean: the joined attention of the integer family is forced, and its tables have one setting (after EveryPair and EveryJoin). -/
import KL.ReachJoin
set_option linter.unusedSectionVars false
namespace KL.Reach.Int
open Finset Function Spec KL.Ints Nemotron Sized Deal
open Llama (pA cA sum_tile)
open Ten (Soft Join)
open Every.Device (close_laid)
attribute [local instance] Reach.far
variable {c : Cells} {W W' : World} {e : Env} {A : Soft} {D : Data} {i a s r l x : ℕ} {S V : ℕ → ℤ}
theorem either (f : fair c) (h : A = near c ∨ A = apart c) : A.ok ∧ ({ A with m := 0, rest := 0 } : Soft).ok ∧ A.cells = some c ∧ A.weight = (fall c).weight ∧ A.octave = (fall c).step := by
  have o : A.ok := by rcases h with rfl | rfl; exacts [(fair_ok f).1.1, (of_decide_eq_true f).2.2.1]
  have k := of_decide_eq_true o
  exact ⟨o, decide_eq_true ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, Nat.zero_le _, Nat.zero_le _, k.2.2.2.2.2.2.2⟩, by rcases h with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩⟩
theorem both_small {x y : ℤ} (h : prime ∣ x - y) (hx : 2 * |x| < prime) (hy : 2 * |y| < prime) : x = y := sub_eq_zero.1 (zero_of_small h (by have := abs_sub x y; omega))
/-- What an entry of scores gives. -/
theorem entry (f : fair c) (h : A = near c ∨ A = apart c) {t : Cell} {sto} (small : ∀ key, 2 * |(sto key).val W e| < prime) (b : Bits (t.bits W e) A.width) (z : Zero (A.entry t) W e) (y : Zero (beside A t sto) W e) :
    let g := (A.argument t).val W e; (0 ≤ g ∧ g ≤ 2 ^ 62) ∧ (sto "P").val W e = (fall c).weight g ∧ (marks A t).val W e = 2 ^ 14 * (if g = 0 then 1 else 0) + (if g ≤ (fall c).step then 1 else 0) ∧
      (t.bits W e A.late = 0 ∨ t.bits W e A.late = 1 ∧ (fall c).weight g = 0 ∧ g ≠ 0 ∧ (fall c).step < g) := by
  obtain ⟨o, o', u, w, s⟩ := either f h
  obtain ⟨g, ⟨c1, c2⟩, ⟨f1, f2⟩, mk, lt⟩ := Soft.laid o b z rfl
  have cl := close_laid o' u (of_decide_eq_true f).2.1 b z rfl
  values [beside, c1, f1] at y
  have P := y.2.2
  rw [eq_of_small y.1 (small _) (c2.trans (by norm_num)), eq_of_small y.2.1 (small _) (f2.trans (by norm_num))] at P
  rw [← w, ← s]
  exact ⟨g, eq_of_small P (small _) ((abs_mul_le c2 f2).trans (by norm_num)), by values [marks, mk, cl.1], lt.imp_right fun v => ⟨v.1, mul_eq_zero_of_left v.2.1 _, v.2.2, cl.2.1 v.1⟩⟩
variable [Z : Shape] [Deal]
local instance : Fold := folded room
local instance : Folds room := ⟨fun _ => ⟨rfl, le_rfl⟩⟩
omit Z [Deal] in
theorem room_tiled : room.tiled := by simp [Batch.tiled, Batch.broad, Reach.long]
omit [Deal] in
theorem fresh {more : List Var} (h : ∀ v ∈ more, v.name < 90) (n j) : vals (update e ⟨n, 93⟩ j) (laced more) = vals e (laced more) := by
  simp [row, map_update (l := more) (v := ⟨n, 93⟩) fun u m => (show u.name < 93 by have := h u m; omega).ne]
omit [Deal] in
theorem fresh' (n j) : vals (update e ⟨n, 93⟩ j) parted = vals e parted := by simp [row]
omit Z in
theorem cut_is {k j} (hr : r < 8192) (hj : j < 32) : cutAt a s k = segOf (time a s r) (32 * k + j) := by unfold cutAt segOf time; split_ifs <;> omega
omit Z in
theorem val_sees (hD : Based Deal.data W) (H : Here room a s r e) : rowSees.val W e = if Seen (time a s r) (e seg) then 1 else 0 := by
  have p := place H.ok; rw [H.row] at p; obtain ⟨-, h2, h3, -⟩ := H.span room_tiled
  rw [val_seen hD H.ok, H.card, H.slot, cut_is p.2.2 h2, h3]; simp only [Seen, (time_is p.2.2).2]
omit Z in
/-- A sum over the keys of the segment at e. -/
theorem val_inPart (hW : Based (tiles room ++ Deal.data) W) (H : Here room a s r e) {x : Ex} {F : ℕ → ℤ}
    (h : ∀ k, Near (e room.span) k → ∀ j < 32, (segOf (time a s r) (32 * k + j) = e seg ∨ r < 32 * k + j) → x.val W (update (atKey room e k j) (Axis.keyspan room) k) = if 32 * k + j ≤ r then F (32 * k + j - 2048 * e seg) else 0) :
    (inPart x).val W e = if Seen (time a s r) (e seg) then ∑ y ∈ range (ownLast (time a s r) (e seg) + 1), F y else 0 := by
  have hB := room_tiled; obtain ⟨h1, -⟩ := H.span hB; have p := place H.ok; rw [H.row] at p
  rw [← sum_seg, (time_is p.2.2).2]
  refine sum_seen hB (hW.mono (List.subset_append_left ..)) H (zero_add r).symm (by rw [least, if_pos (by exact h1)]; rfl) fun k m j hj => ?_
  have o := ((H.atKey hB m hj).update (Axis.keyspan room) (i := k) (by have := most_lt (B := room) h1 m.2; simp at *; omega))
  rw [Ex.val_mul, val_part (hW.mono (List.subset_append_right ..)) o.ok, o.card, o.slot, update_self, cut_is p.2.2 hj, show update (atKey room e k j) (Axis.keyspan room) k seg = e seg by simp [atKey], Nat.sub_zero]
  by_cases u : segOf (time a s r) (32 * k + j) = e seg; · simp [u, h k m j hj (.inl u)]
  simp [u]
/-- A segment's sums under the level x. -/
structure Counted (c : Cells) (W : World) (e : Env) (marks total mix : Ex) (S V : ℕ → ℤ) (l : ℕ) (x : ℤ) : Prop where
  ge : ∀ r ≤ l, 0 ≤ x - S r
  marks : marks.val W e = 2 ^ 14 * ∑ r ∈ range (l + 1), (if x - S r = 0 then 1 else 0) + ∑ r ∈ range (l + 1), if x - S r ≤ (fall c).step then 1 else 0
  total : total.val W e = ∑ r ∈ range (l + 1), (fall c).weight (x - S r) * 1
  mix : mix.val W e = ∑ r ∈ range (l + 1), (fall c).weight (x - S r) * V r
variable (f : fair c)
include f
omit f in
/-- The level at a key is that of its segment. -/
theorem under_val (hW : Based (tiles room ++ Deal.data) W) (H : Here room a s r e) {k j} (hk : Near (e room.span) k) (hj : j < 32) :
    ((triangle room * (keyPart * held i "near/top" parted)).sums [room.span, Axis.keyspan room, seg]).val W (atKey room e k j) = W ⟨.cell, i, "near/top"⟩ [a, s, r, segOf (time a s r) (32 * k + j), e gA, e hA] := by
  have hB := room_tiled; obtain ⟨h1, -⟩ := H.span hB; have p := place H.ok; rw [H.row] at p
  have o := ((H.atKey hB hk hj).update (Axis.keyspan room) (i := k) (by have := most_lt (B := room) h1 hk.2; simp at *; omega))
  refine (Eq.trans (by simp [triangle, mul_sum]) (sum_tile hB (hW.mono (List.subset_append_left ..)) H hk hj (x := .sum seg (keyPart * held i "near/top" parted)))).trans ?_
  rw [Ex.val_sum, sum_congr rfl (g := fun y => if segOf (time a s r) (32 * k + j) = y then W ⟨.cell, i, "near/top"⟩ [a, s, r, y, e gA, e hA] else 0) fun y m => ?_, sum_ite_eq,
    if_pos (mem_range.2 (by have := most_lt (B := room) h1 hk.2; unfold segOf; simp at *; split_ifs <;> omega))]
  have o' := o.update seg (Nat.le_of_lt_succ (mem_range.1 m))
  rw [Ex.val_mul, val_part (hW.mono (List.subset_append_right ..)) o'.ok, o'.card, o'.slot, update_self, update_other (by simp), update_self, cut_is p.2.2 hj]
  values [o'.tok]; simp [atKey]
theorem near_entry (hW : Based (tiles room ++ Deal.data) W) (h : (nearTable c i).own.Hold W) (y : ∀ e, Ok e → Zero (beside (near c) (nearCell i) fun key => held i key (tiled room [gA, hA])) W e) (H : Here room a s r e)
    (R : Rows i W a s r (e gA) (e hA) (e pA) (e cA) (time a s r) S V) {k j} (hk : Near (e room.span) k) (hj : j < 32) {x} (hx : 32 * k + j ≤ r → W ⟨.cell, i, "near/top"⟩ [a, s, r, segOf (time a s r) (32 * k + j), e gA, e hA] = x ∧ |x| ≤ 2 ^ 64) :
    let e' := atKey room e k j; let g := x - S (time a s (32 * k + j)); let q := 32 * k + j ≤ r
    (held i "P" (tiled room [gA, hA])).val W e' = (if q then (fall c).weight g else 0) ∧ (marks (near c) (nearCell i)).val W e' = (if q then 2 ^ 14 * (if g = 0 then 1 else 0) + (if g ≤ (fall c).step then 1 else 0) else 0) ∧ (q → 0 ≤ g) := by
    intro e' g q
    have hT := hW.mono (List.subset_append_left ..); have hB := room_tiled; obtain ⟨h1, h2, h3, -⟩ := H.span hB; have p := place H.ok; rw [H.card, H.slot, H.row] at p
    replace R (k) (m : k ≤ r) := R a p.1 s p.2.1 k (by omega) rfl (by unfold time; omega)
    have ce := abs_le.1 (show |(near c).ceiling| ≤ _ from (of_decide_eq_true (fair_ok f).1.1).2.2.2.2.1)
    have H' : Here room a s r e' := H.atKey hB hk hj; have tl := tile_to hB h1 hk.2 hk.1
    obtain ⟨b, z⟩ := tab_at (h _ H'.ok); obtain ⟨z, ze⟩ := zero_append.1 z
    obtain ⟨g0, g1, g2, g3⟩ := entry f (.inl rfl) (t := nearCell i) (sto := fun key => held i key (tiled room [gA, hA])) (fun _ => hW.small ..) b ze (y _ H'.ok)
    have top := under_val (i := i) hW H hk hj
    have lt : (later room).val W e' = if 32 * k + j ≤ r then 0 else 1 := by
      rw [show later room = ahead (Axis.tile room) from rfl, val_own hB hT H'.ok]; simp [e', atKey, tl.1, tl.2.1]; split_ifs <;> omega
    have sc (m : 32 * k + j ≤ r) : (scoreOf room i).val W e' = S (time a s (32 * k + j)) := by
      rw [← (R _ m).1.1, scoreOf, Ex.val_mul, val_wordOf]
      have u := sum_tile hB hT H hk hj (x := (held i "q" (tok room [gA, hA, pA, cA]) * held i "k" (earlier room [hA, pA, cA])).sums [pA, cA])
      have H2 := H'.update (Axis.keyspan room) (i := k) (by have := most_lt (B := room) h1 hk.2; simp at *; omega)
      refine congrArg _ ((Eq.trans (by simp [triangle, mul_sum, mul_assoc, e']) u).trans (H2.sum pA rfl fun p hp H' => H'.sum cA rfl fun d hd H' => ?_))
      values [List.foldr_nil, H'.tok, Nemotron.vals_earlier, H'.card, H'.slot]
      simp [e', atKey]
    simp only [zero_cons, Ex.val_sub, Ex.val_mul, Ex.val_num, Cell.val_plane, lt] at z
    rw [top] at z
    generalize ((near c).argument (nearCell i)).val W e' = u at *
    by_cases m : 32 * k + j ≤ r <;> simp only [q, m, if_true, if_false, zero_mul] at z ⊢
    · have := abs_le.1 (R _ m).1.2; have := abs_le.1 (hx m).2; rw [sc m, (hx m).1, show (nearCell i).bits W e' (near c).late = 0 by have := zero_of_le z.2.1 (by omega) (by omega); omega] at z
      obtain rfl : u = g := by have := zero_of_le z.1 (by omega) (by omega); simp only [g]; omega
      exact ⟨g1, g2, fun _ => g0.1⟩
    · have := zero_of_le z.2.1 (by omega) (by omega)
      obtain ⟨-, v1, v2, v3⟩ := g3.resolve_left (by omega)
      exact ⟨g1.trans v1, by rw [g2, if_neg v2, if_neg v3.not_ge]; rfl, nofun⟩
theorem near_sums (hW : Based (tiles room ++ Deal.data) W) (h : (nearTable c i).own.Hold W) (y : ∀ e, Ok e → Zero (beside (near c) (nearCell i) fun key => held i key (tiled room [gA, hA])) W e) (H : Here room a s r e)
    (R : Rows i W a s r (e gA) (e hA) (e pA) (e cA) (time a s r) S V) {x} (hx : Seen (time a s r) (e seg) → (held i "near/top" parted).val W e = x ∧ |x| ≤ 2 ^ 64) :
    let P := held i "P" (tiled room [gA, hA]); let t := time a s r; let o := ownFirst t (e seg); let l := ownLast t (e seg); let seen (F : ℕ → ℤ) := if Seen t (e seg) then ∑ y ∈ range (l + 1), F y else 0
    (Seen t (e seg) → ∀ y ≤ l, 0 ≤ x - S (o + y)) ∧ (inPart (marks (near c) (nearCell i))).val W e = seen (fun y => 2 ^ 14 * (if x - S (o + y) = 0 then 1 else 0) + if x - S (o + y) ≤ (fall c).step then 1 else 0) ∧
      (inPart P).val W e = seen (fun y => (fall c).weight (x - S (o + y)) * 1) ∧ (inPart (P * held i "v" (earlier room [hA, pA, cA]))).val W e = seen fun y => (fall c).weight (x - S (o + y)) * V (o + y) := by
  intro P t o l seen
  have p := place H.ok; rw [H.card, H.slot, H.row] at p; have ti := time_is (a := a) (s := s) p.2.2; obtain ⟨h1, h2, h3, -⟩ := H.span room_tiled
  have en (k) (hk : Near (e room.span) k) (j) (hj : j < 32) (u : segOf t (32 * k + j) = e seg ∨ r < 32 * k + j) := near_entry f hW h y H R hk hj (x := x) fun m => by
    have u := u.resolve_right m.not_gt
    have := hx (by rw [Seen, ← u, ti.2]; unfold segOf; split_ifs <;> omega)
    rw [u]; values [H.tok] at this; exact this
  have at' {k j} (u : segOf t (32 * k + j) = e seg ∨ r < 32 * k + j) (m : 32 * k + j ≤ r) : o + (32 * k + j - 2048 * e seg) = time a s (32 * k + j) := by
    have u := u.resolve_right m.not_gt; simp only [o, ownFirst, t, ti.1, ← u]; unfold segOf time; split_ifs <;> omega
  have tl (k j) : P.val W (update (atKey room e k j) (Axis.keyspan room) k) = P.val W (atKey room e k j) := by simp [P, tiled]
  refine ⟨fun u z m => ?_, val_inPart hW H fun k m j hj u => ?_, val_inPart hW H fun k m j hj u => ?_, val_inPart hW H fun k m j hj u => ?_⟩
  · have w : segOf t (2048 * e seg + z) = e seg ∧ 2048 * e seg + z ≤ r := by simp only [Seen, l, t, ti.2, segOf, ownLast] at u m ⊢; split_ifs at u m ⊢ <;> omega
    have := (en ((2048 * e seg + z) / 32) (by have := Fold.le_most (e room.span); rw [Near, least, if_pos (by exact h1)]; omega) ((2048 * e seg + z) % 32) (by omega) (.inl (by rw [Nat.div_add_mod]; exact w.1))).2.2
    rw [Nat.div_add_mod] at this; rw [show o + z = time a s (2048 * e seg + z) by simp only [o, ownFirst, t, ti.1, time]; omega]; exact this w.2
  · rw [show (marks (near c) (nearCell i)).val W (update _ _ k) = (marks (near c) (nearCell i)).val W (atKey room e k j) by simp [marks, nearCell, Ints.cell, Cell.bits, tiled], (en k m j hj u).2.1]
    exact if_ctx_congr .rfl (fun q => by rw [at' u q]) fun _ => rfl
  · rw [tl, (en k m j hj u).1]; exact if_ctx_congr .rfl (fun q => by rw [at' u q, mul_one]) fun _ => rfl
  rw [Ex.val_mul, tl, (en k m j hj u).1]
  split_ifs with q
  exacts [by rw [at' u q, ← (R a p.1 s p.2.1 _ (by omega) rfl (by unfold time; omega)).2.1]; simp [atKey, H.card, H.slot], zero_mul _]
theorem near_counted (hW : Based (tiles room ++ Deal.data) W) (h : (nearTable c i).own.Hold W) (y : ∀ e, Ok e → Zero (beside (near c) (nearCell i) fun key => held i key (tiled room [gA, hA])) W e) (H : Here room a s r e)
    (R : Rows i W a s r (e gA) (e hA) (e pA) (e cA) (time a s r) S V) (u : Seen (time a s r) (e seg)) {x} (hx : (held i "near/top" parted).val W e = x) (hb : |x| ≤ 2 ^ 64) : let P := held i "P" (tiled room [gA, hA]); let o := ownFirst (time a s r) (e seg)
    Counted c W e (inPart (marks (near c) (nearCell i))) (inPart P) (inPart (P * held i "v" (earlier room [hA, pA, cA]))) (S <| o + ·) (V <| o + ·) (ownLast (time a s r) (e seg)) x := by
  have z := near_sums f hW h y H R fun _ => ⟨hx, hb⟩
  simp only [if_pos u] at z
  exact ⟨z.1 u, z.2.1.trans (by rw [sum_add_distrib, mul_sum]), z.2.2.1, z.2.2.2⟩
variable (ok : Deal.ok)
include ok
theorem far_counted (hW : Based Deal.data W) (hl : l < pieces) (h : (farTable c i l).own.Hold W) (y : ∀ e, Ok e → Zero (beside (apart c) (farCell i l) fun key => held (farLayer i l) ("far/" ++ key) square) W e)
    (cp : ∀ e, Ok e → ∀ key ∈ ["k", "v"], (copy i l key).val W e = (fetched l ⟨.cell, i, key⟩ [hA, pA, cA]).val W e) (H : Here room a x r e)
    (R : Rows i W a (asks l a) r (e gA) (e hA) (e pA) (e cA) (time a (asks l a) r) S V) {u} (hx : (held (farLayer i l) "far/top" laced).val W e = u) (hb : |u| ≤ 2 ^ 64) : let P := held (farLayer i l) ("far/" ++ "P") square
    Counted c W e ((marks (apart c) (farCell i l)).sums [fold, Axis.key]) (P.sums [fold, Axis.key]) ((P * copy i l "v").sums [fold, Axis.key]) (S <| farStart l a x + ·) (V <| farStart l a x + ·) 2047 u := by
  intro P
  have p := place H.ok; rw [H.card, H.slot, H.row] at p; have w := (sees_far (a := a) ok p.2.2 hl (show x < 2 by omega)).within; have := abs_le.1 hb
  replace R (k) (m : k < 2048) := have z := far_key ok p.1 hl x k; z.2 ▸ R _ z.1.1 _ z.1.2.1 _ (by omega) z.1.2.2 (by omega)
  have en (k) (hk : k < 64) (j) (hj : j < 32) : let e' := update (update e fold k) Axis.key j; let o := farStart l a x + (32 * k + j); let g := u - S o
      (P.val W e' = (fall c).weight g * 1 ∧ (P * copy i l "v").val W e' = (fall c).weight g * V o) ∧ (marks (apart c) (farCell i l)).val W e' = 2 ^ 14 * (if g = 0 then 1 else 0) + (if g ≤ (fall c).step then 1 else 0) ∧ 0 ≤ g := by
    intro e' o g
    have H' : Here room a x r e' := (H.update fold (Nat.le_of_lt_succ hk)).update Axis.key (Nat.le_of_lt_succ hj)
    obtain ⟨b, z⟩ := tab_at (h _ H'.ok); obtain ⟨z, ze⟩ := zero_cons.1 z
    obtain ⟨g0, g1, g2, -⟩ := entry f (.inr rfl) (t := farCell i l) (sto := fun key => held (farLayer i l) ("far/" ++ key) square) (fun _ => hW.small ..) b ze (y _ H'.ok)
    have at' {e} (H : Here room a x r e) (key m) := (cp e H.ok key m).trans (val_fetched ok hW H.ok hl ⟨.cell, i, key⟩ (fs := [hA, pA, cA]) (by simp))
    have sc : (farScore i l).val W e' = S o := by
      rw [← (R _ (by omega)).1.1, farScore, Ex.val_mul, val_wordOf]
      refine congrArg _ (H'.sum pA rfl fun p hp H' => H'.sum cA rfl fun d hd H' => ?_)
      rw [List.foldr_nil, Ex.val_mul, at' H' _ (.head _), val_asked ok hW H'.ok hl, H'.card, H'.slot]
      values [(H'.aside (x := asks l a) (Nat.lt_succ_of_le (keys_lt ok hl).1)).tok]
      simp [e']
    have tp : (held (farLayer i l) "far/top" laced).val W e' = u := by rw [← hx]; simp [e']
    rw [Ex.val_sub, Ex.val_sub, sc, tp] at z
    generalize ((apart c).argument (farCell i l)).val W e' = v at *
    have := abs_le.1 (show |S o| ≤ _ from (R (32 * k + j) (by omega)).1.2)
    obtain rfl : v = g := by have := zero_of_le z (by omega) (by omega); simp only [g]; omega
    refine ⟨⟨g1.trans (mul_one _).symm, ?_⟩, g2, g0.1⟩
    rw [Ex.val_mul, g1, at' H' _ (.tail _ (.head _)), ← (R _ (by omega)).2.1, H'.card, H'.slot]; simp [e']
  have sm {a : Ex} {F : ℕ → ℤ} (k : ∀ k < 64, ∀ j < 32, a.val W (update (update e fold k) Axis.key j) = F (32 * k + j)) : (a.sums [fold, Axis.key]).val W e = ∑ r ∈ range (2047 + 1), F r :=
    (sum_congr rfl fun u m => sum_congr rfl fun j m' => k u (mem_range.1 m) j (mem_range.1 m')).trans (sum_range_mul F 64 32).symm
  refine ⟨fun k m => ?_, (sm (F := fun k => 2 ^ 14 * (if u - S (farStart l a x + k) = 0 then 1 else 0) + if u - S (farStart l a x + k) ≤ (fall c).step then 1 else 0) fun k m j m' => (en k m j m').2.1).trans (by rw [sum_add_distrib, mul_sum]),
    sm (F := fun k => (fall c).weight (u - S (farStart l a x + k)) * 1) fun k m j m' => (en k m j m').1.1, sm (F := fun k => (fall c).weight (u - S (farStart l a x + k)) * V (farStart l a x + k)) fun k m j m' => (en k m j m').1.2⟩
  have := (en (k / 32) (by omega) (k % 32) (by omega)).2.2
  rwa [Nat.div_add_mod] at this
omit ok [Deal] in
/-- A segment's words and stores. -/
theorem segment_forced {t : Cell} {mk top level total mix total' mix' : Ex} {more} (h : (segment c t mk top level more).At W e) (fr : ∀ n j, vals (update e ⟨n, 93⟩ j) t.ixs = vals e t.ixs) (hl : l ≤ 8191) {T} (hT : top.val W e = T ∧ |T| ≤ 2 ^ 61)
    (small : ∀ x ∈ [level, total', mix'], 2 * |x.val W e| < prime) (m : total' - total ∈ more ∧ mix' - mix ∈ more) (hV : ∀ r ≤ l, |V r| ≤ 2 ^ 15) (C : ∀ x, level.val W e = x → |x| ≤ 2 ^ 64 → Counted c W e mk total mix S V l x) :
    (∀ r ≤ l, S r ≤ T) ∧ (atTop halving (past c) t).val W e = ∑ r ∈ range (l + 1), (if T - S r = 0 then 1 else 0) ∧
      (weighed halving t * total').val W e = (fall c).share T S 1 l ∧ (weighed halving t * mix').val W e = (fall c).share T S V l := by
  obtain ⟨-, o, b, p⟩ := fair_ok f; obtain ⟨z, y⟩ := zero_append.1 h.zero
  obtain ⟨⟨u, v⟩, w1, w2, w3⟩ := tops_forced o p hl fr (h.bitsOf (.head _)) z hT (small _ (.head _)) fun x a b => ⟨(C x a b).ge, (C x a b).marks⟩
  replace C := C _ u v
  have q := Fall.part_le o (V := V) (peak := 2 ^ 15) (show largest S l ≤ T from w1 _ (first_is ..).1)
  have q1 : (fall c).part T S 1 l ≤ 8192 * 8355711 := q.1.2.trans (mul_le_mul (by omega) b (o.sizes.1.le.trans (o.zero ▸ (o.range 0 le_rfl).2)) (by omega))
  have y1 := y _ m.1; have y2 := y _ m.2
  rw [Ex.val_sub, C.total] at y1; rw [Ex.val_sub, C.mix] at y2
  exact ⟨w1, w2, congrArg₂ _ w3 (eq_of_small y1 (small _ (by simp)) ((abs_of_nonneg q.1.1).trans_le (q1.trans (by norm_num)))), congrArg₂ _ w3 (eq_of_small y2 (small _ (by simp)) ((q.2 hV).trans (by omega)))⟩
omit f ok in
theorem val_factor {far : Bool} (hW : Based Deal.data W) (H : Here room a s r e) (sw : (switch i "far").val W e = if far then 1 else 0) : (factor i).val W e = if several far (time a s r) then 1 else 32 := by
  have p := (place H.ok).2.2; rw [H.row] at p; obtain ⟨-, h2, h3, -⟩ := H.span room_tiled
  values [factor, sw, val_late hW H.ok, val_beyond hW H.ok, H.card, H.slot, several, (time_is p).2, cutAt]
  unfold time; cases far <;> simp <;> split_ifs <;> omega
/-- **The rules force the joined output.** -/
theorem attends_forced {far : Bool} (hW : Based (tiles room ++ Deal.data) W) (h : (attends c i).Hold W) (sw : ∀ e, (switch i "far").val W e = if far then 1 else 0) (hf : far → (farAll c i).Hold W) (H : Here room a s r e)
    (R : Rows i W a s r (e gA) (e hA) (e pA) (e cA) (time a s r) S V) (hV : ∀ t, |V t| ≤ 2 ^ 15) (hσ : |W.weights i "words/o" [e gA, e hA]| ≤ 2 ^ 44) : let o := attended c far (W.weights i "words/o" [e gA, e hA]) S V (time a s r)
    W ⟨.cell, i, "o/value"⟩ [a, s, r, e gA, e hA, e pA, e cA] + 128 = o ∧ |o| ≤ 2 ^ 15 := by
  have hD := hW.mono (List.subset_append_right ..); have hT := hW.mono (List.subset_append_left ..)
  have p := place H.ok; rw [H.card, H.slot, H.row] at p
  obtain ⟨⟨k, -⟩, o, most, -⟩ := fair_ok f
  have h0 := (h e H.ok).of_all (.tail _ (.tail _ (.tail _ (.head _)))); have nr := h.of_all (.tail _ (.tail _ (.head _)))
  have w := h0.bitsOf (.head _); have oc := h0.bitsOf (.tail _ (.head _)); have y : Zero _ W _ := h0.zero
  have tie : ties ≤ 17 := Nat.size_le.2 (by have := (chunk_lt (a := 0) (s := 0) ok).2; omega)
  have tp := w.spell 0 35; have bd := abs_le.1 (show |(near c).bound| ≤ _ from (of_decide_eq_true k).2.2.2.1)
  obtain ⟨T, hT', tb⟩ : ∃ T, W ⟨.cell, i, "row_top"⟩ [a, s, r, e gA, e hA] = T ∧ |T| ≤ 2 ^ 61 := by
    have := y _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    values [rowTop, H.tok] at this
    exact ⟨_, eq_of_small this (hW.small ..) (by values [words, H.tok] at tp ⊢; rw [abs_le]; omega), by values [words, H.tok] at tp ⊢; rw [abs_le]; omega⟩
  have own (j) (hj : j < 4) : let e' := update e seg j; let t := time a s r; let o := ownFirst t j; let l := ownLast t j; let seen (x : ℤ) := if Seen t j then x else 0
      (Seen t j → ∀ y ≤ l, S (o + y) ≤ T) ∧ (atTop halving (past c) (nearTops i)).val W e' = seen (∑ y ∈ range (l + 1), if T - S (o + y) = 0 then 1 else 0) ∧
        (weighed halving (nearTops i) * held i "near/total" parted).val W e' = seen ((fall c).share T (S <| o + ·) 1 l) ∧ (weighed halving (nearTops i) * held i "near/mix" (parted [pA, cA])).val W e' = seen ((fall c).share T (S <| o + ·) (V <| o + ·) l) := by
    intro e' t o l seen
    have H' : Here room a s r e' := H.update seg (Nat.le_of_lt_succ hj); have z := nr e' H'.ok; have v := val_sees hD H'; have y := zero_append.1 z.zero
    rw [show e' seg = j from update_self ..] at v
    by_cases u : Seen t j <;> simp only [seen, u, if_true, if_false, t] at v ⊢
    · have := fun x => near_counted (x := x) f hW (h.of_all (.head _)) (fun e he => (zero_append.1 (zero_append.1 (nr e he).zero).2).1) H' (S := S) (V := V) (by simpa [e'] using R) (by rwa [show e' seg = j from update_self ..])
      rw [show e' seg = j from update_self ..] at this
      have := segment_forced f (S := (S <| o + ·)) (V := (V <| o + ·)) (t := nearTops i) ⟨zero_append.2 ⟨(tops_seen v).1 y.1, y.2⟩, z.bits, nofun⟩ fresh' (sees_own (far := far) u).within.2.2 (T := T) ⟨by values [rowTop, H'.tok]; simpa [e'] using hT', tb⟩ (by simp [hW.small])
        ⟨List.mem_append_right _ (.head _), List.mem_append_right _ (.tail _ (.head _))⟩ (fun _ _ => hV _) fun x u v => this x u v
      exact ⟨fun _ => this.1, this.2⟩
    have := tops_unseen v (by decide) fresh' (z.bitsOf (.head _)) y.1
    exact ⟨nofun, this.1, by rw [Ex.val_mul, this.2, zero_mul], by rw [Ex.val_mul, this.2, zero_mul]⟩
  have far' (u : far) (l) (hl : l < pieces) (q : asks l a = s) (x) (hx : x < 2) := have H' := H.aside hx; have g := (hf u).of_all (List.mem_map_of_mem (List.mem_range.2 hl)); have g' := g.of_all (.tail _ (.head _))
    segment_forced f (S := (S <| farStart l a x + ·)) (V := (V <| farStart l a x + ·)) (g' _ H'.ok) (fresh (more := []) nofun) (show 2047 ≤ 8191 by omega) (T := T)
      ⟨by rw [val_asked ok hD H'.ok hl, H'.card, q, ← hT']; values [rowTop, (H'.aside (x := s) (by omega)).tok]; simp, tb⟩ (by simp [hW.small])
      ⟨List.mem_append_left _ (List.mem_append_right _ (.head _)), List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _)))⟩ (fun _ _ => hV _) fun y v v' => far_counted f ok hD hl (g.of_all (.head _))
        (fun e he => (zero_append.1 (zero_append.1 (zero_append.1 (g' e he).zero).2).1).1) (fun e he key m => both_small (Ex.val_sub .. ▸ (zero_append.1 (zero_append.1 (g' e he).zero).2).2 _ (List.mem_map_of_mem m)) (hW.small ..)
          (by rw [val_fetched ok hD he hl _ (by simp)]; exact hW.small ..)) H' (by simpa [q] using R) v v'
  have s1 := val_cuts ok hD H (sw e) (F := fun o l => ∑ r ∈ range (l + 1), if T - S (o + r) = 0 then 1 else 0) (fun j m => (own j m).2.1) fun u l a b x d => (far' u l a b x d).2.1
  have s2 := val_cuts ok hD H (sw e) (F := fun o l => (fall c).share T (S <| o + ·) 1 l) (fun j m => (own j m).2.2.1) fun u l a b x d => (far' u l a b x d).2.2.1
  have s3 := val_cuts ok hD H (sw e) (F := fun o l => (fall c).share T (S <| o + ·) (V <| o + ·) l) (fun j m => (own j m).2.2.2) fun u l a b x d => (far' u l a b x d).2.2.2
  have fc := val_factor hD H (sw e)
  obtain ⟨rr, z⟩ := tab_at ((h e H.ok).of_all (.tail _ (.head _)))
  values [rowRules, joinedOf, String.reduceAppend, List.append_nil, s1, s2, s3, fc, words, H.tok] at y z w oc rr
  obtain ⟨y1, y2, y3, y4, y5, -⟩ := y
  have tm : time a s r < 2 ^ 17 := by have := chunk_lt (a := a) (s := s) ok; unfold time; omega
  have fl := cuts_keys (far := far) (t := time a s r) fun k => if T - S k = 0 then 1 else 0; have fl' := Every.sum_flags (fun k => T - S (since far (time a s r) + k) = 0) (time a s r - since far (time a s r) + 1)
  have := w.spell 35 ties; have := two_pow_le tie
  have tt : top far (time a s r) S = T := top_is (fun o l m => (sees_cases ok p.2.1 p.2.2 m).elim (fun ⟨j, u, v⟩ => v.1 ▸ v.2 ▸ (own j u.lt).1 u) fun ⟨u, l, a, b, x, d, v⟩ => v.1 ▸ v.2 ▸ (far' u l a b x d).1)
    (by have := zero_of_le y1 (by omega) (by omega); omega)
  obtain ⟨⟨j1, j2⟩, j3⟩ := Fall.merged_le o (far := far) (t := time a s r) (S := S) (V := V) (peak := 2 ^ 15)
  replace j3 := j3 fun _ _ => hV _
  have j0 := (mul_pos (two_pow_pos _) o.sizes.1).trans_le j1
  replace j2 : (fall c).merged far (time a s r) S 1 ≤ 2 ^ 17 * (2 ^ 22 * 8355711) := j2.trans (mul_le_mul (by omega) (mul_le_mul_of_nonneg_left most (two_pow_pos _).le) (mul_nonneg (two_pow_pos _).le (o.sizes.1.le.trans (o.zero ▸ (o.range 0 le_rfl).2))) (by omega))
  rw [← tt] at y2 y4
  change prime ∣ 2 * (_ * (fall c).merged far _ S 1) - _ at y2; change prime ∣ _ - (fall c).merged far _ S V at y4
  have := oc.spell 0 16
  have ov := eq_of_small y5 (hW.small ..) (by rw [abs_le]; omega)
  rw [eq_of_small y4 (hW.small ..) (j3.trans (by omega)), mul_comm (ite ..), mul_assoc] at z
  intro o'
  have e1 : W ⟨.cell, i, "o/value"⟩ [a, s, r, e gA, e hA, e pA, e cA] + 128 = o' := by
    rw [show o' = _ from attended_eq f ..]
    refine Every.averaged w le_rfl rr (by omega) (.inr rfl) (by split_ifs <;> rw [abs_le] <;> omega) (.inr ?_) (σ := _ * 2 ^ 27) (by rw [abs_le] at *; omega) (by rw [abs_le]; omega) y2 (by rw [mul_comm _ (2 ^ 27)]; exact y3) z
    rw [abs_le] at j3 ⊢; split_ifs <;> omega
  exact ⟨e1, e1 ▸ (by rw [abs_le]; omega)⟩

/-! ## One setting -/
omit ok
variable {X : Data} {F : Tensors → Prop}
omit Z [Deal] in
theorem scores_one (h : A = near c ∨ A = apart c) {key ixs j} {first : Ex} {more} (k : ∀ u ∈ first.names, u.kind = .cell → u.key ∉ [key]) : let t := Ints.cell j key ixs; (tab t A.width [] ((first - A.argument t) :: more ++ A.entry t)).One X F := by
  intro t W W' e _ _ _ _ same h₁ h₂ j hj
  have o := (either f h).1
  obtain ⟨b, z⟩ := tab_at h₁; obtain ⟨b', z'⟩ := tab_at h₂; obtain ⟨z, ze⟩ := zero_append.1 z; obtain ⟨z', ze'⟩ := zero_append.1 z'
  have g := (Soft.laid o b ze rfl).1; have g' := (Soft.laid o b' ze' rfl).1
  refine Soft.unique o b b' ze ze' ?_ hj
  simp only [zero_cons, Ex.val_sub, Every.Device.apart same first k] at z z'
  have := zero_of_le (z.1.sub z'.1) (by omega) (by omega); omega
theorem near_one : (nearTable c i).One X F := by
  intro W W' e _ _ _ _ same h₁ h₂ j hj
  have o := (either f (.inl rfl)).1
  obtain ⟨b, z⟩ := tab_at h₁; obtain ⟨b', z'⟩ := tab_at h₂; obtain ⟨z, ze⟩ := zero_append.1 z; obtain ⟨z', ze'⟩ := zero_append.1 z'
  obtain ⟨g, -, -, -, u⟩ := Soft.laid o b ze rfl; obtain ⟨g', -, -, -, u'⟩ := Soft.laid o b' ze' rfl
  refine Soft.unique o b b' ze ze' ?_ hj
  have ap (x : Ex) (k) := Every.Device.apart same x k
  rw [zero_cons, zero_cons, Ex.val_sub, Ex.val_sub _ (later room), Ex.val_sub ((near c).argument _), Ex.val_mul (.num _), Cell.val_plane] at z z'
  rw [ap _ (by simp +contextual [scoreOf, wordOf, triangle, keyPart, datum, later, ahead, Fold.on, or_imp]), ap (later room) (by simp +contextual [datum, later, ahead, Fold.on, or_imp])] at z'
  have := zero_of_le (z.2.1.sub z'.2.1) (by omega) (by omega)
  rw [show (nearCell i).bits W e (near c).late = (nearCell i).bits W' e (near c).late by omega, Ex.val_num] at z; rw [Ex.val_num] at z'
  have := zero_of_le (z.1.sub z'.1) (by omega) (by omega); omega
theorem far_one : (farTable c i l).One X F := scores_one f (.inr rfl) (more := []) (by simp +contextual [farScore, wordOf, asked, asking, copy, or_imp])
omit f in
theorem output_one : (outputTable i).One X F := by
  intro W W' e _ _ _ _ same h h' j hj
  obtain ⟨r, z⟩ := tab_at h; obtain ⟨r', z'⟩ := tab_at h'
  have ap := Every.Device.apart same
  simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, val_pow2, ap (held i "mix" _) (by simp), ap (held i "o/value" _) (by simp), ap (factor i) (by simp +contextual [factor, switch, late, rowBeyond, datum, or_imp]),
    ap ((words i).number (35 + ties) 27) fun u m _ => by simp [names_number m, words, Ints.cell]] at z z'
  simp only [Cell.val_number] at z z'
  have := r.spell 0 70; have := r'.spell 0 70
  have := zero_of_le (z.1.sub z'.1) (by omega) (by omega)
  exact (r.inj (k := j) r' (first := 0) (n := 70) (by omega) (by omega) (by rwa [zero_add]) :)
end KL.Reach.Int
