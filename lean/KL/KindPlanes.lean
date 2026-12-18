-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KindPlanes.lean: what holds of a check matrix and its planes at every string. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import KL.KindMade
import KL.Rules
namespace KL.Run
open Finset Function KL.Dist

variable (kinds : Kinds) (made : List (ℕ × ℕ × Made))
/-- The label, the kind of the matrix and the code of the plane. -/
def origin (id : ℕ) : ℕ × ℕ × ℕ := match made.lookup id with | some (l, .matrix kind ..) => (l, kind % 2 ^ 24, kind / 2 ^ 24) | _ => 0
/-- The leaf is this plane, on so many rows and columns. -/
def isPlane (id : ℕ) (o : ℕ × ℕ × ℕ) (rows cols : ℕ) : Bool := let kind := o.2.1 + 2 ^ 24 * o.2.2
  made.lookup id = some (o.1, .matrix kind [rows - 1, cols - 1] (2 ^ 127 * rows)) ∧ o.2.1 < 2 ^ 24 ∧ (kinds.find kind).isNone ∧ 0 < rows
/-- The leaf is K on all slots of all sides. -/
def isWhole (id : ℕ) (o : ℕ × ℕ × ℕ) (k : MatKind) : Bool := made.lookup id = some (o.1, .matrix o.2.1 [k.sides * k.slots - 1, k.shape.sums - 1] k.shape.bound) ∧
  k.offsets = false ∧ k.places = [k.slots] ∧ k.more = [] ∧ k.shape.bound < 2 ^ 126
def upTo (n name : ℕ) : Var := ⟨n - 1, name⟩
namespace Shape
variable (h : Shape) (j : ℕ)
def run : ℕ := blocksOf h.S (h.deal j) / 2
def first : ℕ := ∑ i ∈ range j, blocksOf h.S (h.deal i)
def place : Aff := ⟨0, [(h.S, upTo h.sides 0), (1, upTo h.S 1)]⟩
/-- K's columns of dealing j by the planes. -/
def product (room K sign slot half block letter : ℕ) : Claim := let k := (h.deal j).1
  let u := upTo 2 2; let b := upTo (h.run j) 3; let l := upTo 16 4; let c := upTo (h.S / 2 ^ k) 5; let a := upTo (2 ^ k) 6; let q := upTo (k + 1) 7
  let f : Aff := ⟨0, [(h.firsts j, upTo h.sides 0), (k + 1, c), (1, q)]⟩
  equal (.leaf K, [h.place, ⟨16 * h.first j, [(16 * h.run j, u), (16, b), (1, l)]⟩]) [⟨1, [c, a, q], [(.leaf sign, [h.place, num 0]),
    (.leaf slot, [h.place, ⟨0, [(2 ^ k, c), (1, a)]⟩]), leaf half [a, q], (.leaf block, [f, ⟨0, [(room, u), (1, b)]⟩]), (.leaf letter, [f, var l])]⟩]
def inOrder (room slot : ℕ) : Claim := equal (.leaf slot, [h.place, var (upTo room 2)]) [KL.one (.tie 0, [var (upTo h.S 1), var (upTo room 2)])]
end Shape
def bitHalves (k half : ℕ) : List Claim := (List.range (k + 1)).map fun q => let i := if q = k then 0 else q
  equal (.leaf half, [⟨0, [(2 ^ (i + 1), upTo (2 ^ (k - 1 - i)) 0), (2 ^ i, upTo 2 1), (1, upTo (2 ^ i) 2)]⟩, num q]) [one (.tie 0, [var (upTo 2 1), num (if q = k then 0 else 1)])]
def cols (id : ℕ) : ℕ := (made.lookup id).elim 0 fun q => q.2.shape.getD 1 0 + 1
/-- **The check.** -/
def Kinds.grants (f : Fact) : Bool := let o := origin made (f.ids.headD 0); (kinds.find o.2.1).any fun k => let h := k.shape; let j := o.2.2 / 8 % 4; let room := o.2.2 / 32
  let blocks : Bool := o.2.2 % 8 = 4 ∧ blocksOf h.S (h.deal j) = 2 * h.run j ∧ h.run j ≤ room
  match f with
  | .even K n => isWhole made K o k ∧ h.S ∣ n ∧ n ≤ h.sides * h.S
  | .oneHot M t n => isPlane kinds made M o t n ∧ (o.2.2 % 8 = 2 ∧ h.S ≤ n ∨ blocks ∧ 2 * room ≤ n)
  | .implies [block, K, sign, slot, half, letter] _ L => let plane id w := isPlane kinds made id (o.1, o.2.1, w + 8 * j)
      L.gives = ⟨[h.product j room K sign slot half block letter], []⟩ ∧ isWhole made K o k ∧ blocks ∧ j < 3 ∧ h.S ≤ cols made slot ∧ isPlane kinds made block o (h.sides * h.firsts j) (2 * room) ∧
      plane sign 1 (h.sides * h.S) 1 ∧ plane slot 2 (h.sides * h.S) (cols made slot) ∧ plane half 5 (2 ^ (h.deal j).1) ((h.deal j).1 + 1) ∧ plane letter 3 (h.sides * h.firsts j) 16
  | .implies [x] _ L => o.2.2 = 2 ∧ L.gives = ⟨[h.inOrder (cols made x) x], []⟩ ∧ isPlane kinds made x o (h.sides * h.S) (cols made x) ∨
      o.2.2 % 8 = 5 ∧ L.gives = ⟨bitHalves (h.deal j).1 x, []⟩ ∧ isPlane kinds made x o (2 ^ (h.deal j).1) ((h.deal j).1 + 1)
  | _ => false

/-! ## Soundness -/

theorem tried_all {h : Shape} {x} {P : Side → Prop} (a : ∀ lo, P (attempt x h lo)) : ∀ left lo, P (tried x h left lo)
  | 0, _ => a _
  | left + 1, _ => by rw [tried]; split; exacts [a _, tried_all a left _]
theorem dealt_ok {h : Shape} (ok : h.ok) (x s j) : let D := (h.matrix x s).deal j; D.Good h.S ∧ D.k = (h.deal j).1 ∧ D.blocks = blocksOf h.S (h.deal j) ∧ (j = 0 → ∀ y < h.S, D.sl y / 2 = y) := by
  rw [Shape.matrix, tried_one]
  refine tried_all (P := fun z => (z.deal j).Good h.S ∧ (z.deal j).k = _ ∧ (z.deal j).blocks = _ ∧ (j = 0 → ∀ y < h.S, (z.deal j).sl y / 2 = y)) (fun lo => ?_) _ _
  obtain ⟨a, b, c, -⟩ := attempt_good ok x lo
  obtain _ | _ | j := j
  · exact ⟨a, rfl, rfl, fun _ y hy => (congrArg (· / 2) ((cubes_ok (x lo (h.S / 4)) true ok.2.1).2 ⟨y, hy⟩)).trans (show (2 * y + _ % 2) / 2 = y by omega)⟩
  exacts [⟨b, rfl, rfl, nofun⟩, ⟨c, rfl, rfl, nofun⟩]
theorem split_at {n a b : ℕ} (h : b < n) : (n * a + b) / n = a ∧ (n * a + b) % n = b :=
  ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]⟩
theorem below {n m a b : ℕ} (h : a < m) (h' : b < n) : n * a + b < m * n := by have := Nat.mul_le_mul_left n h; rw [Nat.mul_succ, mul_comm n m] at this; omega
variable {kinds made} {p : ℕ} [Big p] {G : Ground p} (gen : G.gen = kinds.gen p) (raw : Raw) (data : Leaves (ZMod p)) {id : ℕ} {o : ℕ × ℕ × ℕ} {k : MatKind} (e : kinds.find o.2.1 = some k)
include gen e
theorem plane_val {rows cols} (h : isPlane kinds made id o rows cols) {i} (hi : i < rows) (t) :
    make G raw made data id [i, t] = if t ≤ cols - 1 then ((k.plane (k.draw (bytesOf (raw o.1))) o.2.2 i t : ℤ) : ZMod p) else 0 := by
  obtain ⟨a, b, c, d⟩ := of_decide_eq_true h
  have high := Big.high (p := p)
  rw [make_lookup a]
  simp only [Made.val, clip, Made.shape]
  refine if_congr (by simp; omega) ?_ rfl
  rw [sizes, if_pos ((sum_le_card_nsmul _ _ (2 ^ 127) fun _ _ => (ZMod.natAbs_valMinAbs_le _).trans (by omega)).trans_eq (by simp [Nat.sub_add_cancel d, mul_comm])), gen, Kinds.gen,
    Option.isNone_iff_eq_none.1 c]
  simp only [Kinds.plane, add_comm o.2.1, split_at b, e, Option.elim, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
theorem whole_val (h : isWhole made id o k) {s x t} (hs : s < k.shape.sides) (hx : x < k.slots) (ht : t < k.shape.sums) : let z := k.draw (bytesOf (raw o.1)) s
    make G raw made data id [k.slots * s + x, t] = entryK k.slots z.A z.B z.C x t ∧ (entryK k.slots z.A z.B z.C x t).natAbs < 2 ^ 126 := by
  intro z
  obtain ⟨a, b, c, d, small⟩ := of_decide_eq_true h
  have rows : k.rows = k.sides * k.slots := by simp [MatKind.rows, MatKind.count, MatKind.shelves, b, c, d]
  have col := column_le (find_ok e) (raw o.1) t
  have low := below (show s < k.sides by simpa [MatKind.shape, MatKind.shelves, d] using hs) hx
  have is : k.entry (k.draw (bytesOf (raw o.1))) (k.slots * s + x) t = entryK k.slots z.A z.B z.C x t := by
    simp only [MatKind.entry, rows, low, ht, b, MatKind.K, MatKind.shelves, c, d, shelved, seat, List.sum_singleton, split_at hx, zero_add, and_self, if_true, Bool.false_eq_true, if_false]; rfl
  rw [rows, MatKind.bound, b] at col
  refine ⟨?_, is ▸ ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 low)).trans col).trans_lt small⟩
  rw [make_lookup a]
  refine (clip_in _ (In.pair (by omega) (by omega))).trans ?_
  simp only [gen, Kinds.gen, e, List.headD_cons, Nat.sub_add_cancel (Nat.zero_lt_of_lt low)]
  exact (if_pos (le_trans (sum_le_sum fun i _ => Dist.natAbs_le _) col)).trans (congrArg _ is)
theorem even_ok (h : isWhole made id o k) {n} (hn : n ≤ k.shape.sides) (l) : Even (sizes (make G raw made data id) (k.slots * n) l) := by
  by_cases g : ∃ t < k.shape.sums, l = [t]
  swap
  · rw [sizes, sum_eq_zero fun i _ => ?_]; · exact .zero
    have := (find_ok e).1
    rw [make_lookup (of_decide_eq_true h).1, Made.val, clip, if_neg fun a => g ?_]; · simp
    obtain ⟨_, _, t, ht, ⟨⟩⟩ := In.two a
    obtain ⟨a, _, _, d⟩ := matrix_good this (bytesOf 0) 0
    exact ⟨t, by have := a.block 0; omega, rfl⟩
  obtain ⟨t, ht, rfl⟩ := g
  have ok := (find_ok e).1
  rw [sizes, mul_comm, sum_range_mul]
  refine even_sum _ fun s hs => ?_
  replace hs := (mem_range.1 hs).trans_le hn
  have H := draw_holds ok (raw o.1) ⟨s, hs⟩
  have r {q} (f : fair k.shape.S q) : 0 < (dl f).r := Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega) f.1)
  have two (z) (t) : 2 ∣ ∑ x, (k.shape.mat ok).K z x t := by
    refine Fin.addCases (fun t => ?_) (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) t <;> simp only [Mat.K, Fin.addCases_left, Fin.addCases_right] <;> refine dvd_neg.1 ⟨_, (Mat.off_eq _ (r ?_) _ _).symm⟩
    exacts [ok.2.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2.2.2]
  rw [← Int.even_coe_nat, even_iff_two_dvd, Nat.cast_sum, sum_range]
  refine (dvd_iff_dvd_of_dvd_sub ?_).2 (two ((k.shape.mat ok).drawn (((k.lay ok).read (raw o.1)).2 ⟨s, hs⟩)) ⟨t, ht.trans_eq (mat_sums ok).symm⟩)
  erw [← sum_sub_distrib]
  refine dvd_sum fun x _ => ?_
  obtain ⟨a, b⟩ := whole_val gen raw data e h hs x.2 ht
  have := Big.low (p := p)
  rw [a, ← entryK_eq H.a H.b H.c x x.2, (ZMod.valMinAbs_spec ..).2 ⟨rfl, by omega, by omega⟩]
  exact (by omega : ∀ v : ℤ, 2 ∣ v.natAbs - v) _
omit e in
/-- **What the check grants is true at every string.** -/
theorem Kinds.grants_ok {f} (h : kinds.grants made f) : f.Says G (make G raw made data) 0 := by
  obtain ⟨k, e, h⟩ := (Option.any_eq_true ..).1 h
  generalize origin made _ = o at e h
  have ok := (find_ok e).1
  have D s := dealt_ok ok (bytesOf (raw o.1)) (k.skip + s)
  have S0 : 0 < k.slots := ok.1
  have up {E : Env} (he : Ok E) {n} (h : 0 < n) (i) : E (upTo n i) < n := (he _).trans_lt (Nat.sub_lt h one_pos)
  dsimp only at h
  split at h <;> simp only [decide_eq_true_eq, reduceCtorEq] at h
  · obtain ⟨a, ⟨n, rfl⟩, c⟩ := h
    exact even_ok gen raw data e a (Nat.le_of_mul_le_mul_left (mul_comm k.shape.sides _ ▸ c) S0)
  · refine fun s hs => ?_
    simp only [plane_val gen raw data e h.1 hs, MatKind.plane]
    suffices H : ∀ i n, i < n → ∀ i', (if i' ≤ n - 1 then ((if i' = i then 1 else 0 : ℤ) : ZMod p) else 0) = if i' = i then 1 else 0 by
      obtain ⟨a, b⟩ | ⟨⟨a, b, c⟩, d⟩ := h.2 <;> rw [a] <;> refine (fun g => ⟨_, g, H _ _ g⟩) (lt_of_lt_of_le ?_ ‹_›)
      · exact (D _ _).1.slot _ (Nat.mod_lt _ S0)
      · have := (D (s / k.shape.firsts (o.2.2 / 8 % 4)) (o.2.2 / 8 % 4)).1.block (s % k.shape.firsts (o.2.2 / 8 % 4))
        rw [MatKind.draw]; rw [(D _ _).2.2.1, b] at this ⊢; rw [Nat.mul_div_cancel_left _ two_pos]
        exact below (Nat.div_lt_of_lt_mul (by omega)) ((Nat.mod_lt _ (by omega)).trans_le c)
    exact fun i n _ i' => by split_ifs <;> first | omega | simp
  · obtain ⟨a, whole, ⟨four, c, d⟩, low, wide, block, sign, slot, half, letter⟩ := h
    intro τ ρ now same _ _
    generalize hj : o.2.2 / 8 % 4 = j at *
    simp only [List.forall_mem_cons] at same
    refine a ▸ ⟨List.forall_mem_singleton.2 (holds_equal.2 fun E he ρ' _ => ?_), nofun⟩
    have hs := up he ok.2.2.2.2.2.1 0
    have hx := up he S0 1
    obtain ⟨good, e1, e2, -⟩ := D (E (upTo k.shape.sides 0)) j
    have hb := up he (n := k.shape.run j) (by have := good.block 0; omega) 3
    have hu := up he two_pos 2
    have hl := up he (n := 16) (by omega) 4
    have pos : 0 < 2 ^ (k.shape.deal j).1 := by positivity
    have cubes : k.slots / 2 ^ (k.shape.deal j).1 * 2 ^ (k.shape.deal j).1 = k.slots := Nat.div_mul_cancel (e1 ▸ Dvd.intro_left _ good.sizes.2.2.1.symm)
    have hy := good.slot _ hx
    have top {n} (h : 0 < n) (i) : (upTo n i).top + 1 = n := Nat.sub_add_cancel h
    simp only [sumT_cons, sumT_nil, Term.val, sumOver_cons, sumOver_nil, top pos, top (Nat.succ_pos _), prodF_cons, prodF_nil, Head.val_leaf, val_leaf, same]
    generalize hn : (k.shape.deal j).1 = n at *
    have col : ∀ t < 16 * (2 * k.shape.run j), let z := k.shape.matrix (bytesOf (raw o.1)) (k.skip + E (upTo k.shape.sides 0))
        16 * k.shape.first j + t < k.shape.sums ∧ ∀ x < k.slots, entryK k.slots z.A z.B z.C x (16 * k.shape.first j + t) = (z.deal j).entry x t := fun t ht => by
      have b0 := (D (E (upTo k.shape.sides 0)) 0).2.2.1
      have b1 := (D (E (upTo k.shape.sides 0)) 1).2.2.1
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      all_goals
        simp only [Shape.first, Shape.sums, entryK, sum_range_succ, sum_range_zero, Side.deal, Shape.deal] at b0 b1 c ⊢
        refine ⟨by omega, fun x hx => ?_⟩
        split_ifs <;> first | omega | (congr 1; omega)
    simp [Shape.place, Aff.val, var, num, upTo, show k.shape.S = k.slots from rfl] at hs hx hb hu hl hy good e1 e2 col wide ⊢
    generalize E ⟨k.shape.sides - 1, 0⟩ = s, E ⟨k.slots - 1, 1⟩ = x, E ⟨1, 2⟩ = u, E ⟨k.shape.run j - 1, 3⟩ = b, E ⟨15, 4⟩ = l at *
    have code w (hw : w < 8) : (w + 8 * j) % 8 = w ∧ (w + 8 * j) / 8 % 4 = j := by omega
    obtain ⟨c1, c2⟩ := col (16 * k.shape.run j * u + (16 * b + l)) (by obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
                                                                       all_goals omega)
    have at' {id w} := @plane_val _ made _ _ _ gen raw data id (o.1, o.2.1, w) _ e
    have slot t := at' slot (below hs hx :) t
    simp only [MatKind.plane, code 2 (by omega), split_at hx, MatKind.draw] at slot
    rw [(whole_val gen raw data e whole hs hx c1).1, MatKind.draw, c2 x hx, Deal.entry, Deal.row, e1, Nat.sub_add_cancel (Nat.pos_of_mul_pos_right (cubes ▸ S0 :))]
    generalize hw : Deal.sl _ x = w at *
    have hc : w / 2 / 2 ^ n < k.slots / 2 ^ n := Nat.div_lt_of_lt_mul (by rwa [mul_comm, cubes])
    have ha := Nat.mod_lt (w / 2) pos
    rw [sum_eq_single_of_mem _ (mem_range.2 hc) fun c _ ne => sum_eq_zero fun a h => sum_eq_zero fun _ _ => by
        simp [slot, show 2 ^ n * c + a ≠ w / 2 from fun g => ne (g ▸ (split_at (mem_range.1 h)).1).symm],
      sum_eq_single_of_mem _ (mem_range.2 ha) fun a h ne => sum_eq_zero fun _ _ => by
        simp [slot, show 2 ^ n * (w / 2 / 2 ^ n) + a ≠ w / 2 from fun g => ne (by have := Nat.div_add_mod (w / 2) (2 ^ n); omega)], Int.cast_mul, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have hf : (n + 1) * (w / 2 / 2 ^ n) + q < k.shape.firsts j := by rw [Shape.firsts, hn]; exact below hc (mem_range.1 hq)
    have cell := below (Nat.lt_succ_of_le hu) (hb.trans_le d)
    have := mem_range.1 hq
    rw [slot, at' sign (below hs hx :), at' half ha, at' letter (below hs hf), plane_val gen raw data e block (below hs hf), Nat.div_add_mod, if_pos le_rfl, if_pos (c := w / 2 ≤ _) (by omega),
      if_pos (c := q ≤ _) (by omega), if_pos (c := l ≤ _) (by omega), if_pos (c := _ + b ≤ _) (by omega)]
    simp only [MatKind.plane, code 1 (by omega), code 3 (by omega), code 5 (by omega), four, hj, hn, split_at hx, split_at hf, MatKind.draw, hw, e2.trans c, Nat.mul_div_cancel_left _ two_pos, Deal.mix, mul_comm (w / 2 / _),
      digit_eq (hb.trans_le d) ((Nat.mod_lt _ (Nat.zero_lt_of_lt hb)).trans_le d), mul_assoc 16, ← add_assoc (16 * _), ← mul_add 16, split_at hl]
    generalize UInt32.toNat _ = y
    have : (u = y / k.shape.run j ∧ b = y % k.shape.run j) ↔ y = k.shape.run j * u + b := ⟨fun g => by rw [g.1, g.2, Nat.div_add_mod], fun g => by simp [g, split_at hb]⟩
    simp only [this]
    split_ifs <;> simp
  · intro τ ρ now same _ _
    obtain ⟨a, b, c⟩ | ⟨a, b, c⟩ := h <;> refine b ▸ ⟨?_, nofun⟩
    · refine List.forall_mem_singleton.2 (holds_equal.2 fun E he ρ' _ => ?_)
      have hx := up he S0 1
      have := plane_val gen raw data e c (below (up he ok.2.2.2.2.2.1 0) hx :)
      replace this := (this _).trans (if_pos (he ⟨_, 2⟩))
      simp only [MatKind.plane, a, split_at hx, MatKind.draw, Nat.reduceDiv, Nat.zero_mod, (D _ 0).2.2.2 rfl _ hx] at this
      simpa [same, Shape.place, Aff.val, var, eq_comm, upTo, show k.shape.S = k.slots from rfl] using this
    · refine List.forall_mem_map.2 fun q hq => holds_equal.2 fun E he ρ' _ => ?_
      have k5 := (D 0 (o.2.2 / 8 % 4)).2.1 ▸ (D 0 _).1.sizes.1
      have val := @plane_val _ _ _ _ _ gen raw data _ _ _ e _ _ c
      simp only [MatKind.plane, a] at val
      generalize (k.shape.deal _).1 = n at *
      have hq := List.mem_range.1 hq
      obtain ⟨i, hi, lt, bit⟩ : ∃ i, (if q = n then 0 else q) = i ∧ i < n ∧ ∀ a, inHalf n a q = (a / 2 ^ i % 2 = if q = n then 0 else 1) := ⟨_, rfl, by split <;> omega, fun a => by
        unfold inHalf; split <;> simp [Nat.testBit_eq_decide_div_mod_eq]⟩
      have h0 := up he (n := 2 ^ (n - 1 - i)) (by positivity) 0
      have h1 := up he two_pos 1
      have h2 := up he (n := 2 ^ i) (by positivity) 2
      have := val (i := 2 ^ i * (2 * E (upTo (2 ^ (n - 1 - i)) 0) + E (upTo 2 1)) + E (upTo (2 ^ i) 2)) ((below (below h0 h1) h2).trans_eq (by rw [← pow_succ, ← pow_add]; congr 1; omega)) q
      simp only [bit, split_at h2, split_at h1, if_pos (show q ≤ n + 1 - 1 by omega)] at this
      simpa [same, hi, Aff.val, var, num, pow_succ, mul_add, mul_assoc, add_assoc] using this
end KL.Run
