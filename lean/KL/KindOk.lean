-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KindOk.lean: the arrays hold the draw of DistGen. -/
import KL.KindBits
namespace KL.Run
open Finset KL.Sorting KL.Dist HZ Cube Cube2
variable {h : Shape}

def Side.Good (z : Side) (h : Shape) : Prop := z.A.Good h.S ∧ z.B.Good h.S ∧ z.C.Good h.S ∧ 16 * (z.A.blocks + z.B.blocks + z.C.blocks) = h.sums
theorem attempt_good (ok : h.ok) (x lo) : (attempt x h lo).Good h := let ⟨a, b, _, _, _, _, _, p, q, r⟩ := ok; ⟨deal_good p a b .., deal_good q a b .., deal_good r a b .., rfl⟩
theorem tried_good (ok : h.ok) (x) : ∀ left lo, (tried x h left lo).Good h
  | 0, _ => attempt_good ok ..
  | left + 1, _ => by rw [tried]; split; exacts [attempt_good ok .., tried_good ok x left _]
theorem tried_one (x) : ∀ left lo, tried x h.one left lo = tried x h left lo
  | 0, _ => rfl
  | left + 1, _ => by rw [tried, tried, tried_one x left]; rfl
theorem matrix_good (ok : h.ok) (x j) : (h.matrix x j).Good h := by rw [Shape.matrix, tried_one]; exact tried_good ok ..

def Shape.mat (h : Shape) (ok : h.ok) : Dist.Mat := ⟨h.S, h.A, h.tries - 1, dl ok.2.2.2.2.2.2.2.1, dl ok.2.2.2.2.2.2.2.2.1, dl ok.2.2.2.2.2.2.2.2.2, h.sides = 2, dl_slots _, dl_slots _, dl_slots _⟩
structure Side.Holds (z : Side) (m : Dist.Mat) (T : m.T) : Prop where
  a : z.A.Holds m m.hP T.1
  b : z.B.Holds m m.hQ T.2.1
  c : z.C.Holds m m.hR T.2.2
  d : ∀ t : Fin m.sums, z.d.getD t 0 = m.d T t
theorem dl_bits {S q} (h : fair S q) : (dl h).bits S = 256 * strings S q := by
  have s4 : S % 4 = 0 := Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (show 2 ≤ q.1 by have := h.1; omega)).trans (Nat.dvd_of_mod_eq_zero h.2.2.1))
  have n4 : spots S q % 4 = 0 := Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h.2.2.2.2.1) _)
  rw [Dl.bits, show (dl h).B * (dl h).c = spots S q from rfl, strings]; omega
theorem attempt_holds (ok : h.ok) (x lo) : let m := h.mat ok
    (attempt (bytesOf x) h lo).Holds m (m.tryOf (readAt ((layS _ _).pair ((layS _ _).pair (layS _ _))) x (256 * lo))) := by
  intro m
  have ⟨a, b, c, d, _, _, _, p, q, r⟩ := ok
  obtain ⟨p1, p2, p3⟩ := deal_holds m p a b ⟨Nat.lt_of_succ_lt c, d⟩ x true lo
  obtain ⟨q1, q2, q3⟩ := deal_holds m q a b ⟨Nat.lt_of_succ_lt c, d⟩ x false (lo + strings h.S h.a)
  obtain ⟨r1, r2, r3⟩ := deal_holds m r a b ⟨Nat.lt_of_succ_lt c, d⟩ x false (lo + strings h.S h.a + strings h.S h.b)
  rw [read_pair, read_pair, show 256 * lo + m.P.bits m.S = 256 * (lo + strings h.S h.a) from (congrArg _ (dl_bits p)).trans (mul_add ..).symm,
    show _ + m.Q.bits m.S = 256 * (lo + strings h.S h.a + strings h.S h.b) from (congrArg _ (dl_bits q)).trans (mul_add ..).symm]
  refine ⟨p1, q1, r1, fun t => ?_⟩
  simp only [attempt, gather, Task.spawn, Array.getD_eq_getD_getElem?, Array.append_assoc] at p3 q3 r3 ⊢
  refine Fin.addCases (fun t => ?_) (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) t <;> simp only [Mat.d, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
  · erw [Array.getElem?_append_left (t.2.trans_eq p2.symm)]; exact p3 t
  · erw [Array.getElem?_append_right (p2.trans_le le_self_add), p2, Nat.add_sub_cancel_left, Array.getElem?_append_left (t.2.trans_eq q2.symm)]; exact q3 t
  · erw [Array.getElem?_append_right (p2.trans_le le_self_add), p2, Nat.add_sub_cancel_left, Array.getElem?_append_right (q2.trans_le le_self_add), q2, Nat.add_sub_cancel_left]; exact r3 t

theorem seldom_ok {f n i c} (h : seldom f n i c = true) (v : UInt64) (hv : Word.byte c v.toNat ≤ 3) : Word.byte c v.toNat + #{y ∈ Ico i.toNat n.toNat | f y.toUInt64 = v} ≤ 3 := by
  fun_induction seldom f n i c with
  | case1 i c l u g g' m ih =>
    have := Word.succ_n l
    have e := (inside g).1
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.lt_iff_toNat_lt, show (3 : UInt8).toNat = 3 from rfl] at h
    have em : m.toNat = Word.byte c u.toNat := (Word.uget_eq ..).trans (by rw [e])
    have ih := ih h.2
    rw [Word.byte_uset, e, this.1, UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl] at ih
    rw [card_filter, sum_eq_sum_Ico_succ_bot this.2, ← card_filter, show f i.toNat.toUInt64 = u by simp [u]]
    by_cases q : u = v
    · subst q; simp only [if_true] at ih ⊢; omega
    · rw [if_neg (mt UInt64.toNat_inj.1 (Ne.symm q))] at ih; rw [if_neg q]; omega
  | case2 => cases h
  | case3 i c l => rwa [Ico_eq_empty (mt UInt64.lt_iff_toNat_lt.2 l)]
theorem seldom_never {f} (g : UInt64 → UInt64) {n i} (h : seldom (fun x => g (f x)) n i ⟨.replicate 65536 0⟩ = true) : never f n i = true := decide_eq_true fun x _ => by
  have := seldom_ok h (g (f x.toUInt64)) (by simp only [Word.byte, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> decide)
  exact (card_le_card (monotone_filter_right _ fun y _ => congrArg g)).trans_lt (by omega)
theorem four {n : ℕ} (f : ℕ → UInt64) (hf : ∀ x < n, ∀ y < n, f x = f y → x / 2048 = y / 2048) : (¬ ∃ A : Finset (Fin n), #A = 4 ∧ ∀ i ∈ A, ∀ j ∈ A, f i = f j) ↔
    ∀ j < n / 2048 + 1, ∀ x ∈ Ico (2048 * j) (min (2048 * j + 2048) n), #{y ∈ Ico (2048 * j) (min (2048 * j + 2048) n) | f y = f x} < 4 := by
  refine ⟨fun h j _ x _ => not_le.1 fun g => ?_, fun h ⟨A, hA, g⟩ => ?_⟩
  · obtain ⟨B, hB, e⟩ := exists_subset_card_eq g
    exact h ⟨B.attachFin fun y hy => (lt_min_iff.1 (mem_Ico.1 (mem_filter.1 (hB hy)).1).2).2, (card_attachFin ..).trans e, fun a ha b hb =>
      (mem_filter.1 (hB ((mem_attachFin _).1 ha))).2.trans (mem_filter.1 (hB ((mem_attachFin _).1 hb))).2.symm⟩
  · obtain ⟨x, hx⟩ := card_pos.1 (hA ▸ four_pos)
    refine (h (x / 2048) (by omega) x (mem_Ico.2 (by omega))).not_ge (hA.ge.trans (card_le_card_of_injOn Fin.val (fun y hy => ?_) Fin.val_injective.injOn))
    have := hf _ y.2 _ x.2 (g y hy x hx)
    exact mem_filter.2 ⟨mem_Ico.2 (by omega), g y hy x hx⟩
theorem cube_eq {D : Deal} {m : Dist.Mat} {P : Dl} {e z} (H : D.Holds m (P := P) e z) (G : D.Good m.S) (x : Fin m.S) :
    (half D.slot x.1.toUInt64 >>> (D.k + 1).toUInt64).toNat = (z.1.1 x).1 ∧ ((z.1.1 x).1 : ℕ) < 2097152 := by
  have := G.sizes
  have e1 : D.sl x / 2 / 2 ^ D.k = (z.1.1 x).1 := by
    rw [H.slot, H.sizes.1, ← (slotE e).apply_symm_apply (z.1.1 x), Equiv.symm_apply_apply, show ∀ (a : ℕ) (b : Bool), (2 * a + b.toNat) / 2 = a from fun a b => by have := b.toNat_le; omega]; rfl
  have := G.slot x x.2
  have := Nat.div_le_div_left (a := D.sl x / 2) (Nat.pow_le_pow_right (n := 2) (by omega) G.sizes.1) (by omega)
  refine ⟨?_, by omega⟩
  rw [UInt64.toNat_shiftRight, half_n _ (by rw [to64] <;> omega), to64 (by omega), to64 (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul, ← e1]; rfl
theorem passes_iff {z : Side} {ok : h.ok} {T} (H : z.Holds (h.mat ok) (Mat.fix _ T)) (G : z.Good h) : z.passes h.S = true ↔ ¬ Quad ((h.mat ok).fix T) := by
  have hS := ok.2.1
  set f : UInt64 → UInt64 := fun x => ((half z.A.slot x >>> (z.A.k + 1).toUInt64) * 2097152 + (half z.B.slot x >>> (z.B.k + 1).toUInt64)) * 2097152 + (half z.C.slot x >>> (z.C.k + 1).toUInt64) with hf
  have own (i : Fin h.S) : ((((h.mat ok).fix T).1.1.1 i).1 : ℕ) = i / 2 ^ (h.a.1 - 1 + 1) := rfl
  generalize Mat.fix _ T = T at *
  have key (i j : Fin h.S) : f i.1.toUInt64 = f j.1.toUInt64 ↔ (T.1.1.1 i).1 = (T.1.1.1 j).1 ∧ (T.2.1.1.1 i).1 = (T.2.1.1.1 j).1 ∧ (T.2.2.1.1 i).1 = (T.2.2.1.1 j).1 := by
    have a := cube_eq H.a G.1; have b := cube_eq H.b G.2.1; have c := cube_eq H.c G.2.2.1
    have a1 := a i; have a2 := a j; have b1 := b i; have b2 := b j; have c1 := c i; have c2 := c j
    simp only [← Fin.val_inj, ← UInt64.toNat_inj, f, UInt64.toNat_add, UInt64.toNat_mul, show (2097152 : UInt64).toNat = 2097152 from rfl]
    erw [a1.1, a2.1, b1.1, b2.1, c1.1, c2.1]
    omega
  refine Iff.trans ?_ ((four (n := h.S) (f ·.toUInt64) fun x hx y hy e => ?_).symm.trans (not_congr (exists_congr fun A => by simp only [key, Same, imp_and, forall_and]; rfl)))
  · rw [Side.passes, allPar_iff _ (by omega) (by omega)]
    refine forall₂_congr fun j hj => ?_
    have e1 : (2048 * j.toUInt64).toNat = 2048 * j := by rw [UInt64.toNat_mul, to64 (by omega), show (2048 : UInt64).toNat = 2048 from rfl]; omega
    have e2 : (if 2048 * j.toUInt64 + 2048 < h.S.toUInt64 then 2048 * j.toUInt64 + 2048 else h.S.toUInt64).toNat = min (2048 * j + 2048) h.S := by
      simp only [apply_ite UInt64.toNat, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, e1, to64 (show h.S < _ by omega), show (2048 : UInt64).toNat = 2048 from rfl]; split <;> omega
    rw [← e2, ← e1, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
    exact (or_iff_right_of_imp fun g => g.elim (·.elim (seldom_never (f := f) fun w => (w * _) >>> 48) (seldom_never (f := f) fun w => (w * _) >>> 48))
      (seldom_never (f := f) fun w => (w * _) >>> 48)).trans decide_eq_true_iff
  · have := congrArg (fun c : Fin _ => c.1 / 2 ^ (11 - (h.a.1 - 1 + 1))) ((key ⟨x, hx⟩ ⟨y, hy⟩).1 e).1
    have k := ok.2.2.2.2.2.2.2.1
    simpa only [own, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' (show h.a.1 - 1 + 1 ≤ 11 by have := k.1; have := k.2.1; omega)] using! this
theorem try_bits (ok : h.ok) : let m := h.mat ok; m.P.bits m.S + (m.Q.bits m.S + m.R.bits m.S) = 256 * h.strings := by
  simp only [Shape.mat, dl_bits, Shape.strings]; ring
theorem tried_holds (ok : h.ok) (x o) : let m := h.mat ok; let ω := readAt m.lay x (256 * o)
    ∀ left (j : Fin (m.n + 1)), j + left = m.n → (∀ i < j, Quad (m.tryOf (ω i))) → (tried (bytesOf x) h left (o + j * h.strings)).Holds m (m.drawn ω) := by
  intro m ω left
  have at' (j : Fin (m.n + 1)) : (attempt (bytesOf x) h (o + j * h.strings)).Holds m (m.tryOf (ω j)) := by
    have := attempt_holds ok x (o + j * h.strings)
    dsimp only at this
    rwa [mul_add, mul_left_comm, ← try_bits ok, ← read_many] at this
  have pick (j) (a : ∀ i < j, Quad (m.tryOf (ω i))) (b : ¬ Quad (m.tryOf (ω j)) ∨ j = Fin.last _) : m.drawn ω = m.tryOf (ω j) := by
    rw [Mat.drawn, Mat.pick]
    congr 2
    split <;> rename_i g
    · exact le_antisymm (b.elim (fun b => min'_le _ _ (by simpa using b)) fun b => b ▸ Fin.le_last _) (le_min' _ _ _ fun i hi => not_lt.1 fun c => by simp [a i c] at hi)
    · exact (b.resolve_left fun b => g ⟨j, by simpa using b⟩).symm
  induction left with
  | zero => exact fun j e a => pick j a (.inr (Fin.ext e)) ▸ at' j
  | succ left ih =>
    intro j e a
    rw [tried]
    split <;> rename_i g <;> rw [passes_iff (at' j) (attempt_good ok ..)] at g
    · exact pick j a (.inl g) ▸ at' j
    · rw [add_assoc, ← Nat.succ_mul]
      exact ih ⟨j + 1, by omega⟩ (by dsimp only; omega) fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (a i) fun c => Fin.ext c ▸ not_not.1 g
theorem mat_sides (ok : h.ok) (low : h.sides ≤ 2) : (h.mat ok).sides = h.sides := by have := ok.2.2.2.2.2; simp only [Mat.sides, Shape.mat, decide_eq_true_eq]; split <;> omega
theorem mat_bits (ok : h.ok) : (h.mat ok).bits = 256 * (h.tries * h.strings) := by
  rw [Dist.Mat.bits, try_bits ok, mul_left_comm]; exact congrArg (fun n => 256 * (n * _)) (Nat.sub_add_cancel ok.2.2.2.2.1)
theorem mat_sums (ok : h.ok) : (h.mat ok).sums = h.sums := by simp only [Mat.sums, Shape.mat, dl, Shape.sums]; ring
/-- The matrices that a kind passes over, then those that it reads. -/
noncomputable def MatKind.lay (k : MatKind) (ok : k.shape.ok) := (Lay.many k.skip (k.shape.mat ok).lay).pair (Lay.many k.shape.sides (k.shape.mat ok).lay)
/-- **The arrays hold the draw.** -/
theorem draw_holds {k : MatKind} (ok : k.shape.ok) (x) (s : Fin k.shape.sides) : (k.draw (bytesOf x) s).Holds (k.shape.mat ok) ((k.shape.mat ok).drawn (((k.lay ok).read x).2 s)) := by
  have H := tried_holds ok x ((k.skip + s) * (k.shape.tries * k.shape.strings)) _ 0 (zero_add _) (by simp)
  rw [read_zero, MatKind.lay, read_pair, MatKind.draw, Shape.matrix, tried_one]
  dsimp only
  rw [read_many, zero_add, ← add_mul, show (k.skip + s) * (k.shape.mat ok).bits = 256 * ((k.skip + s) * (k.shape.tries * k.shape.strings)) by rw [mat_bits, mul_left_comm]]
  simpa using! H

theorem seat_ok (s : ℕ) : ∀ ns off i, i < s * List.sum ns → let q := seat s ns off i; (q.1 < s ∧ off ≤ q.2.1 ∧ q.2.1 < off + ns.sum) ∧
    ∀ j < s * ns.sum, (seat s ns off j).1 = q.1 → (seat s ns off j).2.1 = q.2.1 → j = i
  | n :: ns, off, i, hi => by
    have ih := seat_ok s ns (off + n)
    have low (i) (g : i < s * n) : i / n < s ∧ i % n < n := have n0 := Nat.pos_of_mul_pos_left (i.zero_le.trans_lt g); ⟨(Nat.div_lt_iff_lt_mul n0).2 g, Nat.mod_lt i n0⟩
    simp only [seat, List.sum_cons, mul_add] at hi ⊢
    split <;> rename_i g
    · refine ⟨by have := low i g; dsimp only; omega, fun j hj => ?_⟩
      split
      · exact fun a b => by rw [← Nat.div_add_mod j n, ← Nat.div_add_mod i n, show j / n = i / n from a, Nat.add_left_cancel b]
      · have := (ih (j - s * n) (by omega)).1; have := low i g; dsimp only; omega
    · obtain ⟨a, b⟩ := ih (i - s * n) (by omega)
      refine ⟨by omega, fun j hj => ?_⟩
      split
      · have := low j ‹_›; dsimp only; omega
      · have := b (j - s * n) (by omega); omega
theorem shelved_ok (s S : ℕ) : ∀ (all : List (List ℕ)) first i, (∀ ns ∈ all, ns.sum ≤ S) → i < s * (all.map List.sum).sum → let q := shelved s all first i
    (first ≤ q.1 ∧ q.1 < first + s * all.length ∧ q.2.1 < S) ∧ ∀ j < s * (all.map List.sum).sum, (shelved s all first j).1 = q.1 → (shelved s all first j).2.1 = q.2.1 → j = i
  | ns :: more, first, i, fit, hi => by
    have ih j := shelved_ok s S more (first + s) j fun x a => fit x (.tail _ a)
    have own := seat_ok s ns 0
    have := fit ns (.head _)
    simp only [shelved, List.map_cons, List.sum_cons, List.length_cons, mul_add, mul_one] at hi ⊢
    split <;> rename_i g
    · refine ⟨by have := (own i g).1; dsimp only; omega, fun j hj => ?_⟩
      split
      · exact fun a b => (own i g).2 j ‹_› (Nat.add_left_cancel a) b
      · have := (ih (j - s * ns.sum) (by omega)).1; have := (own i g).1; dsimp only; omega
    · obtain ⟨a, b⟩ := ih (i - s * ns.sum) (by omega)
      refine ⟨by omega, fun j hj => ?_⟩
      split
      · have := (own j ‹_›).1; dsimp only; omega
      · have := b (j - s * ns.sum) (by omega); omega
variable {k : MatKind} (ok : k.shape.ok ∧ ∀ ns ∈ k.shelves, ns.sum ≤ k.slots)
/-- The matrix and place of a row. -/
def MatKind.emb : Fin k.count ↪ Fin k.shape.sides × Fin (k.shape.mat ok.1).S :=
  ⟨fun i => (⟨_, (shelved_ok _ _ _ 0 _ ok.2 i.2).1.2.1.trans_eq (zero_add _)⟩, ⟨_, (shelved_ok _ _ _ 0 _ ok.2 i.2).1.2.2⟩),
    fun i j e => Fin.ext ((shelved_ok _ _ _ 0 _ ok.2 j.2).2 i i.2 (congrArg (·.1.1) e) (congrArg (·.2.1) e))⟩
theorem K_eq (x i) (t : Fin (k.shape.mat ok.1).sums) : k.K (k.draw (bytesOf x)) i.1 t = (k.shape.mat ok.1).all ((k.lay ok.1).read x).2 (k.emb ok i) t :=
  have H := draw_holds ok.1 x (k.emb ok i).1; entryK_eq H.a H.b H.c (k.emb ok i).2 (k.emb ok i).2.2 t
theorem d_eq (ok : k.shape.ok) (x) (t : Fin (k.shape.mat ok).sums) : k.d (k.draw (bytesOf x)) t =
    2 ^ (k.width - 1) + ∑ s, (k.shape.mat ok).d ((k.shape.mat ok).drawn (((k.lay ok).read x).2 s)) t := by
  rw [sum_congr rfl fun s _ => ((draw_holds ok x s).d t).symm, MatKind.d, sum_range]
theorem K_col (ω t) : ∑ i, ((k.shape.mat ok.1).all ω (k.emb ok i) t).natAbs ≤ k.shape.bound := by
  rw [← sum_map univ (k.emb ok) fun i => ((k.shape.mat ok.1).all ω i t).natAbs]
  refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
  rw [Fintype.sum_prod_type]
  exact (sum_le_card_nsmul _ _ _ fun s _ => (k.shape.mat ok.1).K_le (Nat.lt_of_succ_lt ok.1.2.2.1) (Mat.drawn _ (ω s)) t).trans_eq (by rw [card_fin]; rfl)
theorem d_col (ok : h.ok) (w) (ω : (h.mat ok).X h.sides) (t) : (2 ^ w + ∑ s, (h.mat ok).d ((h.mat ok).drawn (ω s)) t : ℤ).natAbs ≤ h.bound + 2 ^ w := by
  have r {q} (f : fair h.S q) : 0 < (dl f).r := Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega) f.1)
  refine (Int.natAbs_add_le ..).trans ((add_comm ..).trans_le (add_le_add ((Int.natAbs_sum_le ..).trans ?_) (by simp)))
  exact (sum_le_card_nsmul _ _ _ fun s _ => Mat.d_le (m := h.mat ok) (Nat.lt_of_succ_lt ok.2.2.1) (r ok.2.2.2.2.2.2.2.1) (r ok.2.2.2.2.2.2.2.2.1) (r ok.2.2.2.2.2.2.2.2.2) _ t).trans_eq (by rw [card_fin]; rfl)
include ok in
theorem column_le (x t) : ∑ i ∈ range k.rows, (k.entry (k.draw (bytesOf x)) i t).natAbs ≤ k.bound := by
  by_cases g : t < k.shape.sums
  swap; simp [MatKind.entry, g]
  rw [sum_congr rfl fun i hi => by rw [MatKind.entry, if_pos ⟨mem_range.1 hi, g⟩], MatKind.rows, MatKind.bound]
  split
  · rw [sum_range_one, d_eq ok.1 x ⟨t, g.trans_eq (mat_sums _).symm⟩]; exact d_col ..
  · rw [sum_range, sum_congr rfl fun i _ => by rw [K_eq ok x i ⟨t, g.trans_eq (mat_sums _).symm⟩]]; exact K_col ..
end KL.Run
