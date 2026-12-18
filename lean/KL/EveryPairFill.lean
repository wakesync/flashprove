-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryPairFill.lean: a piece's scores can be laid under the levels. -/
import KL.EveryGiven
import KL.EveryWeights
namespace KL.Every.Device
open Finset Function Spec Ints
open Nemotron hiding cell
open Llama (pA cA made)
open Ten (Dims gA hA)
open Ten (Soft)
variable {D : Device} {Z : Site} {G : Given} {peak x : ℤ} {pieces : List Piece} {q : Piece} {W : World} {e : Env} {own : Bool}
/-- With widths that KL/SoftFill takes. -/
abbrev tame (D : Device) : Soft := { D.soft with m := 0, rest := 46 }
theorem tame_ok (ok : D.ok) : D.tame.ok := have o := of_decide_eq_true ((of_decide_eq_true ok).1.1 true)
  decide_eq_true ⟨o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2.1, o.2.2.2.2.2.1, (by norm_num : 46 ≤ 50), o.2.2.2.2.2.2.2⟩
theorem tame_full (full : D.full Z) : @Soft.full D.tame D.soft.heaviest .far := have f := (of_decide_eq_true full).1
  decide_eq_true ⟨f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1, show 2 * (32 * (256 : ℕ) * D.soft.heaviest) ≤ 2 ^ 46 by omega⟩
/-- What a piece's tables need of the check. -/
def Tame (D : Device) : Prop := @Soft.full D.tame D.soft.heaviest .far ∧ (D.join.isSome → 2 * D.soft.bound < 2 ^ D.seam)
theorem tamed (full : D.full Z) : D.Tame := ⟨tame_full full, fun j => ((of_decide_eq_true full).2.2 j).1⟩
theorem shifted {n t j b : ℕ} (hb : b ≤ j) : upTo n (t - n * b) (j - b) = upTo n t j ∧ (∀ r, n * b + (n * (j - b) + r) = n * j + r) ∧ (t - n * b) / n = t / n - b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact ⟨by rw [Nat.add_sub_cancel_left, upTo, upTo, mul_add, Nat.sub_sub], fun r => by rw [Nat.add_sub_cancel_left, mul_add, add_assoc], Nat.sub_mul_div ..⟩
theorem level_first (A : Soft) {n t S} (h : t < n) : drop A n t S 0 = 0 ∧ Every.level A n t S 0 = Ints.largest S t ∧ upTo n t 0 = t := by
  have u : upTo n t 0 = t := by unfold upTo; omega
  have d : drop A n t S 0 = 0 := by simp only [drop, top, u, mul_zero, zero_add, sub_self]; exact Int.toNat_eq_zero.2 (Int.ediv_neg_of_neg_of_pos (by omega) (octave_pos A)).le
  exact ⟨d, by simp [Every.level, d], u⟩
theorem alone (ok : D.ok) (u : ¬D.join.isSome) {n t} (hn : 0 < n) : D.opening n t = t / n ∧ t - n * D.opening n t < n := by
  have := Nat.div_add_mod t n; have := Nat.mod_lt t hn
  rw [opening, (of_decide_eq_true ok).1.2.2.2.2.resolve_left u, one_mul, Nat.div_one]; omega
theorem levelAt_eq (ok : D.ok) {n t j S} (hn : 0 < n) (hb : D.opening n t ≤ j) (hj : j ≤ t / n) : D.levelAt n t S j = Every.level D.soft n (t - n * D.opening n t) (S <| n * D.opening n t + ·) (j - D.opening n t) := by
  simp only [levelAt]; split_ifs with u; · rfl
  have a := alone ok u (t := t) hn; have l := level_first D.soft (S := (S <| n * D.opening n t + ·)) a.2; have s := (shifted (n := n) (t := t) hb).1
  obtain rfl : j = D.opening n t := by omega
  rw [Nat.sub_self] at s ⊢; rw [l.2.1, top, ← s, l.2.2]
theorem levelAt_le (ok : D.ok) {n t j S} {b : ℤ} (hn : 0 < n) (hb : D.opening n t ≤ j) (hj : j ≤ t / n) (hS : ∀ r ≤ t, |S r| ≤ b) : |D.levelAt n t S j| ≤ b ∧ ∀ r ≤ upTo n t j, S (n * j + r) ≤ D.levelAt n t S j := by
  have s := shifted (n := n) (t := t) hb; have l := level_is D.soft (S <| n * D.opening n t + ·) hn (t := t - n * D.opening n t) (j := j - D.opening n t) (by omega)
  have o := (Nat.mul_le_mul_left n (hb.trans hj)).trans (Nat.mul_div_le t n); have f := (first_is (S <| n * D.opening n t + ·) (t - n * D.opening n t)).1
  simp only [s.1, s.2.1, ← levelAt_eq ok hn hb hj] at l
  exact ⟨abs_le.2 ⟨(abs_le.1 (hS _ ((upTo_is hn hj).1 (Nat.zero_le _)).2)).1.trans (l.1 _ (Nat.zero_le _)), l.2.1.trans (abs_le.1 (hS _ (by omega))).2⟩, l.1⟩
theorem entry_at (ok : D.ok) (full : D.Tame) (ho : own ∨ D.join.isSome) {c : Cell} {p} [Decidable p] (hp : own ∨ p) (b : ∀ w, Bits (c.bits W e) w) (s : Spells (c.bits W e) 0 ((D.curve own).fields x))
    (g : if p then 0 ≤ x ∧ x ≤ 2 * D.soft.bound else D.soft.ceiling - D.soft.bound ≤ x ∧ x ≤ D.soft.ceiling + D.soft.bound) :
    Zero ((D.curve own).entry c) W e ∧ ((D.curve own).argument c).val W e = x ∧ (own → c.bits W e (D.curve own).late = if p then 0 else 1) := by
  cases own; swap
  · exact (@Soft.entry_fill W e D.tame _ x .far (tame_ok ok) full.1 c p _ b s g).imp_right (.imp_right fun h _ => h)
  have j := ho.resolve_left nofun; have w := full.2 j; obtain ⟨o, k⟩ := of_decide_eq_true ok
  obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 j; obtain ⟨u, hu, -⟩ := (Option.any_eq_true ..).1 (k J hJ).2
  have o := (of_decide_eq_true (o.1 false)).1
  rw [if_pos (hp.resolve_left nofun)] at g
  simp only [curve, Bool.false_eq_true, if_false, hu, Soft.shaped, Soft.entry, Soft.argument, Soft.fields, Option.elim, false_imp_iff, and_true] at o s ⊢
  have := two_pow_le (of_decide_eq_true o).1.2.1.le; have : 0 ≤ (2 : ℤ) ^ u.cell * u.units.length := by positivity
  exact Cells.fill o b s g.1 (by rcases Cells.either o g.1 with y | ⟨_, y⟩ <;> omega)
/-- What the scores lay at a tile. -/
def gapAt (D : Device) (Z : Site) (G : Given) (q : Piece) : List ℕ → ℤ
  | [a, s, u, j, p, g, h, c] => let t := 32 * (Z.spans * (q.chunks u).1 + (Z.spot q.own j).1) + p; let r := 32 * (Z.spans * (q.chunks u).2 + (Z.spot q.own j).2) + c
    (if r ≤ t then D.levelAt (32 * Z.spans) t (G.score a s g h t) (q.chunks u).2 else D.soft.ceiling) - G.score a s g h t r
  | _ => 0
theorem pair_fill [Dims] (ok : D.ok) (full : D.Tame) (C : Z.Cover D.run pieces) (m : q ∈ pieces)
    (good : ∀ a s, ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ t < 32 * Z.B.spans, ∀ r < 32 * Z.B.spans, |G.score a s g h t r| ≤ D.soft.bound) (i k) : Fills (KeyedAt (i.pair k) tileKeys) fun W => Based (Z.data pieces) W → G.Held D Z i W →
    (∀ e, Ok e → (D.level Z i k q).val W e = D.levelAt (32 * Z.spans) (rowAt Z q e) (G.score (e Z.B.card) (e Z.B.slot) (e gA) (e hA) (rowAt Z q e)) (q.chunks (e q.entry)).2) → (D.laid Z i k q).Hold W := by
  refine (made (keys := tileKeys) (i.pair k) [("piece/scores", fun l => (D.curve q.own).fields (D.gapAt Z G q l))] [("piece/coarse", fun l => (D.curve q.own).step (D.gapAt Z G q l)), ("piece/fine", fun l => (D.curve q.own).factor (D.gapAt Z G q l)),
    ("piece/at_top", fun l => if D.gapAt Z G q l = 0 then 1 else 0), ("piece/P", fun l => (D.curve q.own).weight (D.gapAt Z G q l))] rfl).imp fun W M hW H L e he => ?_
  have R := Site.reads C hW m; have s := Site.spot_le C.ok (he (Z.tile q.own)); have n := C.ok.sizes; obtain ⟨c0, ⟨-, ho⟩, c⟩ := C.entry q m
  replace ho := ho.imp_right fun u => (of_decide_eq_true ok).1.2.2.2.2.resolve_right (by omega)
  replace c := c _ ((Nat.lt_succ_of_le (he q.entry)).trans_eq (Site.entry_top c0)); have hp : e pos ≤ 31 := he _; have hk : e Axis.key ≤ 31 := he _; have hg : e gA < Dims.queries := Ten.gA_lt he; have hh : e hA < Dims.heads := Ten.hA_lt he
  have tl : vals e (tiled Z q) = [e Z.B.card, e Z.B.slot, e q.entry, e (Z.tile q.own), e pos, e gA, e hA, e Axis.key] := by simp
  simp only [Llama.Made, List.forall_mem_cons] at M
  obtain ⟨⟨T, -⟩, U1, U2, U3, U4, -⟩ := M
  replace T := T (vals e (tiled Z q)); replace U1 := U1 (vals e (tiled Z q)); replace U2 := U2 (vals e (tiled Z q)); replace U3 := U3 (vals e (tiled Z q)); replace U4 := U4 (vals e (tiled Z q))
  have sc := val_score (D := D) (i := i) C m hW he; have lv := L _ (he.update (v := Z.row) (i := (Z.spot q.own (e (Z.tile q.own))).1) (by omega)); have lt := R.later e he
  have gx := congrArg (D.gapAt Z G q) tl; have un (y) := val_under C m hW he (x := y)
  generalize D.gapAt Z G q (vals e (tiled Z q)) = x at *
  simp only [gapAt] at gx
  simp only [rowAt, keyAt, mul_assoc, ← add_assoc, ← mul_add, update_self, update_other, Site.row_name, Piece.entry_name, card_name, slot_name, pos_name, Ten.gA_name, Ten.hA_name, ne_eq, Nat.reduceEqDiff, not_false_eq_true] at lv sc
  have sp : q.own → Z.spot q.own (e (Z.tile q.own)) = corner (e (Z.tile true)) := fun u => by rw [u]; rfl
  generalize Z.spot q.own (e (Z.tile q.own)) = σ, q.chunks (e q.entry) = y at *
  have a1 := Nat.mul_le_mul_left Z.spans (Nat.succ_le_of_lt c.1); have le : y.2 ≤ y.1 := by have := c.2.1; split_ifs at this <;> omega
  have a2 := Nat.mul_le_mul_left Z.spans le; rw [Nat.mul_succ] at a1
  have seen : q.own ∨ 32 * (Z.spans * y.2 + σ.2) + e Axis.key ≤ 32 * (Z.spans * y.1 + σ.1) + e pos := (em _).imp_right fun u => by
    have := Nat.mul_le_mul_left Z.spans (Nat.succ_le_of_lt ((if_neg u).mp c.2.1)); rw [Nat.mul_succ] at this; omega
  have lt : q.own → Z.later.val W e = if 32 * (Z.spans * y.2 + σ.2) + e Axis.key ≤ 32 * (Z.spans * y.1 + σ.1) + e pos then 0 else 1 := fun u => by
    have := s.2.1; rw [Site.seen, if_pos u] at this; rw [lt, ← sp u, (if_pos u).mp c.2.1]; split_ifs <;> omega
  have dv : y.2 ≤ (32 * (Z.spans * y.1 + σ.1) + e pos) / (32 * Z.spans) := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm, mul_assoc]; omega)
  have op : D.opening (32 * Z.spans) (32 * (Z.spans * y.1 + σ.1) + e pos) ≤ y.2 := by
    rw [opening, Nat.div_eq_of_lt_le (k := y.1) (n := 32 * Z.spans) (by rw [mul_comm, mul_assoc]; omega) (by rw [mul_comm (y.1 + 1), mul_assoc, mul_add Z.spans]; omega)]; exact c.2.2
  have up := (upTo_is (r := 32 * σ.2 + e Axis.key) (by omega) dv).2
  rw [show 32 * Z.spans * y.2 + (32 * σ.2 + e Axis.key) = 32 * (Z.spans * y.2 + σ.2) + e Axis.key by ring] at up
  generalize ht : 32 * (Z.spans * y.1 + σ.1) + e pos = t, hr : 32 * (Z.spans * y.2 + σ.2) + e Axis.key = r at *
  have b := abs_le.1 (good (e Z.B.card) (e Z.B.slot) (e gA) (by omega) (e hA) (by omega) t (by omega) r (by omega))
  obtain ⟨l1, l2⟩ := levelAt_le ok (by omega) op dv fun r m => good (e Z.B.card) (e Z.B.slot) (e gA) (by omega) (e hA) (by omega) t (by omega) r (by omega)
  replace l2 := fun u => l2 _ (up u)
  rw [show 32 * Z.spans * y.2 + (32 * σ.2 + e Axis.key) = r by rw [← hr]; ring] at l2
  rw [((H (e Z.B.card) (e Z.B.slot) (e gA) (by omega) (e hA) (by omega) t (by omega)).score r (by omega)).1] at sc
  rw [abs_le] at l1
  obtain ⟨z, ar, la⟩ := entry_at ok full ho (c := table Z i k q) seen T.1 T.2 (by split_ifs at gx ⊢ with u; exacts [by have := l2 ⟨by omega, u⟩; omega, by omega])
  obtain ⟨-, ⟨vc, ac⟩, ⟨vf, af⟩, be, -⟩ := Soft.laid ((of_decide_eq_true ok).1.1 q.own) (c := table Z i k q) (T.1 _) z ar.symm
  replace U1 := U1 (ac.trans (by norm_num)); replace U2 := U2 (af.trans (by norm_num)); replace U3 := U3 (by split_ifs <;> simp); replace U4 := U4 ((abs_mul_le ac af).trans (by norm_num))
  refine .all (List.forall_mem_cons.2 ⟨tab_of T.1 (zero_append.2 ⟨?_, z⟩), List.forall_mem_singleton.2 ⟨show Zero _ W e from ?_, nofun, nofun⟩⟩)
  · split_ifs with u
    · have ce : (D.curve q.own).ceiling = D.soft.ceiling := by rw [u]; rfl
      values [un, lv, sc, ar, lt u, la u, ce]
      exact ⟨dvd_eq (by rw [gx]; split_ifs <;> ring), dvd_eq rfl⟩
    · values [un, lv, sc, ar]
      exact dvd_eq (by rw [gx, if_pos (seen.resolve_left u)])
  · have mk : (D.marked Z i k q).val W e = if x = 0 then 1 else 0 := iteInduction (motive := fun y : Ex => y.val W e = _) (fun _ => be) fun _ => U3
    rw [tl] at U1 U2 U4
    values [onTile, U1, U2, U4, mk]
    exact ⟨dvd_eq vc.symm, dvd_eq vf.symm, dvd_eq be.symm, dvd_eq rfl⟩
end KL.Every.Device
