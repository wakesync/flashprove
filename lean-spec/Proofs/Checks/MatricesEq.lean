-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Matrices
import KL.KindOk
open Finset Statements
namespace MatricesEq
open KL.Run (Deal Side Shape MatKind bytesOf deal attempt tried fair spots strings blocksOf)
open Quick.Run (rd8)
theorem rd (x lo n o len) (a : len ≤ 8) (b : o % 32 + len ≤ 32) (c : o + len ≤ 32 * n) {s} (e : s = 32 * lo + o) : (rd8 (bytesOf x lo n) o).toNat % 2 ^ (8 * len) = numberAt x s len := by
  subst e
  rw [← KL.Run.read_word x lo n o (w := 8 * len) (by omega) (by omega) rfl]
  refine Nat.eq_of_testBit_eq fun i => (Nat.testBit_ofBits ..).trans ?_
  rw [numberAt, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  split
  · rw [decide_eq_true ‹_›, Bool.true_and]; show (x ((256 * lo + 8 * o + i) / 256)).testBit ((256 * lo + 8 * o + i) % 256) = _
    rw [show (256 * lo + 8 * o + i) / 256 = (32 * lo + o) / 32 by omega, show (256 * lo + 8 * o + i) % 256 = i + 8 * ((32 * lo + o) % 32) by omega]
  · rw [decide_eq_false ‹_›]; rfl
theorem key_eq (x lo n i) (c : i < 4 * n) {s} (e : s = 32 * lo + 8 * i) : KL.Sorting.key (bytesOf x lo n) i = numberAt x s 8 :=
  (Nat.mod_eq_of_lt (UInt64.toNat_lt _)).symm.trans (rd x lo n (8 * i) 8 le_rfl (by omega) (by omega) e)
theorem rank_eq {n} (f : Fin n → ℕ) (key : ℕ → ℕ) (h : ∀ i, f i = key i) (x : Fin n) : ((Tuple.sort f).symm x : ℕ) = rankOf key n x := by
  obtain ⟨mono, tie⟩ := Tuple.eq_sort_iff.1 (rfl : Tuple.sort f = _)
  generalize Tuple.sort f = σ at *
  obtain ⟨j, rfl⟩ := σ.surjective x
  have lt {i j} (l : i < j) : key (σ i) < key (σ j) ∨ key (σ i) = key (σ j) ∧ (σ i : ℕ) < σ j := by
    rw [← h, ← h]; exact (lt_or_eq_of_le (mono l.le)).imp id fun e => ⟨e, tie _ _ l e⟩
  rw [σ.symm_apply_apply, ← Fin.card_Iio j, rankOf, Nat.count_eq_card_filter_range]
  refine card_bij (fun i _ => (σ i : ℕ)) (fun i m => mem_filter.2 ⟨mem_range.2 (σ i).2, lt (mem_Iio.1 m)⟩) (fun _ _ _ _ e => σ.injective (Fin.ext e)) fun y m => ?_
  obtain ⟨a, b⟩ := mem_filter.1 m
  obtain ⟨i, e⟩ := σ.surjective ⟨y, mem_range.1 a⟩
  have e : (σ i : ℕ) = y := congrArg Fin.val e
  refine ⟨i, mem_Iio.2 ?_, e⟩; subst e
  rcases lt_trichotomy i j with l | rfl | l; exacts [l, by omega, by have := lt l; omega]
structure Same (D : Deal) (E : Dealing) (S A : ℕ) : Prop where
  good : D.Good S
  k : D.k = E.k
  blocks : D.blocks = E.blocks
  halves : E.halves = D.cubes * (D.k + 1)
  vertex : ∀ x < S, D.sl x / 2 = E.vertex x
  sign : ∀ x < S, 1 - 2 * ((D.sl x % 2 : ℕ) : ℤ) = E.sign x
  block : ∀ f < E.halves, (D.block.getD f 0).toNat = E.block f
  letter : ∀ f t, ((D.letter.get! (16 * f + t)).toNat - D.half : ℤ) = if f + t / 16 < E.halves then E.coefficient (f + t / 16) (t % 16) else -(A / 2 : ℕ)
theorem fours {S q} (h : fair S q) : S % 4 = 0 ∧ spots S q % 4 = 0 :=
  ⟨Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (show 2 ≤ q.1 by have := h.1; omega)).trans (Nat.dvd_of_mod_eq_zero h.2.2.1)), Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h.2.2.2.2.1) _)⟩
theorem deal_same {S A q} (h : fair S q) (h0 : 0 < S) (hS : S ≤ 2 ^ 26) (hA : 0 < A ∧ A ≤ 256) (x first lo) :
    Same (deal (bytesOf x) S A q first lo).1 (drawDealing x S A q.1 q.2 (!first) (32 * lo)) S A := by
  obtain ⟨s4, n4⟩ := fours h; have hN := h.2.2.2.2.2; have room := KL.Run.room h
  obtain ⟨-, r⟩ := KL.Run.cubes_ok (bytesOf x lo (S / 4)) first hS
  set b := bytesOf x (lo + S / 4) (5 * (spots S q / 4)) with hb
  obtain ⟨-, r'⟩ : KL.Sorting.Sorts _ _ (KL.Sorting.sorted b (spots S q)) := KL.Sorting.sorted_ok _ hN
  set rank := rankOf (fun f => numberAt x (32 * lo + 8 * (S + f)) 8) (spots S q) with hr
  have rk (f) (hf : f < spots S q) : KL.Sorting.nat (KL.Sorting.sorted b (spots S q)).2 f / 2 = rank f ∧ rank f < spots S q := by
    have e := rank_eq (fun i : Fin (spots S q) => KL.Sorting.key b i) (fun f => numberAt x (32 * lo + 8 * (S + f)) 8) (fun i => key_eq _ _ _ _ (by omega) (by omega)) ⟨f, hf⟩
    have := r' ⟨f, hf⟩; have l := ((Tuple.sort fun i : Fin (spots S q) => KL.Sorting.key b i).symm ⟨f, hf⟩).2
    rw [e] at this l; dsimp only at this l; rw [← hr] at this l; omega
  have k1 (i : Fin S) : KL.Sorting.key (bytesOf x lo (S / 4)) i = numberAt x (32 * lo + 8 * i) 8 := key_eq _ _ _ _ (by omega) rfl
  have sl (i) (hi : i < S) : (deal (bytesOf x) S A q first lo).1.sl i = 2 * (drawDealing x S A q.1 q.2 (!first) (32 * lo)).vertex i + numberAt x (32 * lo + 8 * i) 8 % 2 := by
    refine (r ⟨i, hi⟩).trans ?_; rw [k1]; cases first
    · exact congrArg (2 * · + _) (rank_eq _ (fun i => numberAt x (32 * lo + 8 * i) 8) k1 ⟨i, hi⟩)
    · rfl
  refine ⟨KL.Run.deal_good h h0 hS .., rfl, rfl, rfl, fun i hi => by rw [sl i hi]; omega, fun i hi => by rw [sl i hi, Nat.mul_add_mod, Nat.mod_mod]; rfl, fun f (hf : f < S / 2 ^ q.1 * (q.1 + 1)) => ?_, fun f t => ?_⟩
  · obtain ⟨e, l⟩ := rk f (by omega); have := Nat.div_le_self (rank f) q.2
    simp only [deal, KL.Sorting.spread_get, hf, if_true, Nat.toUInt32_eq, UInt32.toNat_ofNat']
    rw [← hb, e]; exact Nat.mod_eq_of_lt (by omega)
  · show _ = if f + t / 16 < S / 2 ^ q.1 * (q.1 + 1) then ((numberAt x (32 * lo + 8 * (S + spots S q) + 32 * rank (f + t / 16) + 2 * (t % 16)) 2 % A : ℕ) : ℤ) - (A / 2 : ℕ) else _
    rw [Quick.Run.get!_eq, List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
    simp only [deal]; rw [KL.Sorting.spread_get]
    by_cases hf : f + t / 16 < S / 2 ^ q.1 * (q.1 + 1)
    · obtain ⟨e, l⟩ := rk (f + t / 16) (by omega)
      rw [if_pos hf, if_pos (by omega), show (16 * f + t) / 16 = f + t / 16 by omega, show (16 * f + t) % 16 = t % 16 by omega, ← hb, e,
        ← rd x (lo + S / 4) (5 * (spots S q / 4)) (8 * spots S q + 32 * rank (f + t / 16) + 2 * (t % 16)) 2 (by omega) (by omega) (by omega) (by omega)]
      refine congrArg (fun n : ℕ => (n : ℤ) - (A / 2 : ℕ)) ((Nat.mod_eq_of_lt ((Nat.mod_lt _ hA.1).trans_le hA.2)).trans (congrArg (· % A) (Nat.and_two_pow_sub_one_eq_mod _ 16)))
    · rw [if_neg hf, if_neg (by omega)]; simp
theorem Same.entry {D E S A} (s : Same D E S A) {x} (hx : x < S) (t) : D.entry x t = E.entry x t := by
  have v := s.good.slot x hx; rw [s.vertex x hx, s.good.sizes.2.2.1] at v
  unfold Deal.entry Deal.row Dealing.entry; rw [s.sign x hx, s.vertex x hx, ← s.k]
  refine congrArg _ (sum_congr rfl fun q m => ?_)
  have lt : E.vertex x / 2 ^ D.k * (D.k + 1) + q < E.halves := by
    have := (Nat.div_lt_iff_lt_mul (by positivity)).2 v; have := mem_range.1 m; rw [s.halves]; nlinarith
  have i (a) : KL.Run.inHalf D.k a q = true ↔ InHalf D.k a q := by unfold KL.Run.inHalf InHalf; split <;> simp
  simp only [Deal.mix, s.block _ lt, s.letter, Nat.mod_mod, show t % 16 / 16 = 0 by omega, add_zero, lt, if_true, ite_and]; by_cases c : InHalf D.k (E.vertex x % 2 ^ D.k) q
  · rw [if_pos c, if_pos ((i _).2 c)]
  · rw [if_neg c, if_neg (mt (i _).1 c)]
theorem deal_off {h : Shape} (ok : h.ok) {q} (f : fair h.S q) (x first lo) : let D := deal (bytesOf x) h.S h.A q first lo
    D.2.size = 16 * D.1.blocks ∧ ∀ t < 16 * D.1.blocks, 2 * D.2.getD t 0 = -∑ i ∈ range h.S, D.1.entry i t := by
  obtain ⟨H, a, b⟩ := KL.Run.deal_holds (h.mat ok) f ok.1 ok.2.1 ⟨Nat.lt_of_succ_lt ok.2.2.1, ok.2.2.2.1⟩ x first lo
  refine ⟨a.trans (mul_comm ..), fun t l => ?_⟩
  let u : Fin ((KL.Run.dl f).B * 16) := ⟨t, l.trans_eq (mul_comm ..)⟩
  refine (congrArg _ (b u)).trans (((h.mat ok).off_eq (show 0 < q.1 - 1 by have := f.1; omega) _ _).trans ?_)
  rw [sum_range]; exact congrArg _ (sum_congr rfl fun i _ => (KL.Run.entry_eq H i u).symm)
theorem getD_app (a b : Array ℤ) (t) : (a ++ b).getD t 0 = if t < a.size then a.getD t 0 else b.getD (t - a.size) 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]; split <;> rfl
theorem attempt_d {h : Shape} (ok : h.ok) (x lo) {t} (l : t < h.sums) : let z := attempt (bytesOf x) h lo
    2 * z.d.getD t 0 = -∑ i ∈ range h.S, KL.Run.entryK h.S z.A z.B z.C i t := by
  have ⟨_, _, _, _, _, _, _, p, q, r⟩ := ok
  have a := deal_off ok p x true lo; have b := deal_off ok q x false (lo + strings h.S h.a); have c := deal_off ok r x false (lo + strings h.S h.a + strings h.S h.b)
  replace l : t < 16 * ((deal (bytesOf x) h.S h.A h.a true lo).1.blocks + (deal (bytesOf x) h.S h.A h.b false (lo + strings h.S h.a)).1.blocks + (deal (bytesOf x) h.S h.A h.c false (lo + strings h.S h.a + strings h.S h.b)).1.blocks) := l
  simp only [attempt, KL.Run.gather, Task.spawn] at a b c ⊢
  generalize deal _ _ _ h.a true _ = A, deal _ _ _ h.b false (lo + strings h.S h.a) = B, deal _ _ _ h.c false (lo + strings h.S h.a + strings h.S h.b) = C at *
  rw [sum_congr rfl fun i m => by rw [KL.Run.entryK, if_pos (mem_range.1 m)], getD_app, getD_app, Array.size_append, a.1, b.1, ← mul_add]
  by_cases u : t < 16 * A.1.blocks
  · simp only [u, show t < 16 * (A.1.blocks + B.1.blocks) by omega, if_true]; exact a.2 _ u
  by_cases v : t < 16 * (A.1.blocks + B.1.blocks) <;> simp only [u, v, if_true, if_false]
  exacts [b.2 _ (by omega), c.2 _ (by omega)]
variable {k : MatKind} (ok : k.shape.ok) (x : ℕ → ℕ)
include ok
theorem attempt_same (i) : ∀ j < 3, Same ((attempt (bytesOf x) k.shape (i * k.shape.strings)).deal j) ((matrixKindOf k).dealing x i j) k.slots k.range := by
  have ⟨a, b, c, d, _, _, _, p, q, r⟩ := ok
  have by' {q} (f : fair k.slots q) (s) : (drawDealing x k.slots k.range q.1 q.2 s 0).bytes = 32 * strings k.slots q := by
    have := fours f; show 8 * k.slots + 40 * spots k.slots q = _; unfold strings; omega
  have e (j) : (matrixKindOf k).dealing x i j = drawDealing x k.slots k.range (k.dealings.getD j 0).1 (k.dealings.getD j 0).2 (j ≠ 0)
    (i * ∑ e ∈ range 3, (drawDealing x k.slots k.range (k.dealings.getD e 0).1 (k.dealings.getD e 0).2 (e ≠ 0) 0).bytes + ∑ e ∈ range j, (drawDealing x k.slots k.range (k.dealings.getD e 0).1 (k.dealings.getD e 0).2 (e ≠ 0) 0).bytes) := rfl
  intro j l; rw [e]
  interval_cases j <;> simp only [sum_range_succ, sum_range_zero, by' (q := k.dealings.getD 0 0) p, by' (q := k.dealings.getD 1 0) q, by' (q := k.dealings.getD 2 0) r]
  · refine Eq.subst (motive := fun s => Same _ (drawDealing _ _ _ _ _ _ s) _ _) ?_ (deal_same p a b ⟨Nat.lt_of_succ_lt c, d⟩ x true (i * k.shape.strings)); simp only [Shape.strings, MatKind.shape]; ring
  · refine Eq.subst (motive := fun s => Same _ (drawDealing _ _ _ _ _ _ s) _ _) ?_ (deal_same q a b ⟨Nat.lt_of_succ_lt c, d⟩ x false (i * k.shape.strings + strings k.shape.S k.shape.a)); simp only [Shape.strings, MatKind.shape]; ring
  · refine Eq.subst (motive := fun s => Same _ (drawDealing _ _ _ _ _ _ s) _ _) ?_ (deal_same r a b ⟨Nat.lt_of_succ_lt c, d⟩ x false (i * k.shape.strings + strings k.shape.S k.shape.a + strings k.shape.S k.shape.b)); simp only [Shape.strings, MatKind.shape]; ring
theorem good_iff (i) : (attempt (bytesOf x) k.shape (i * k.shape.strings)).passes k.shape.S = true ↔ (matrixKindOf k).Good x i := by
  have H := KL.Run.attempt_holds ok x (i * k.shape.strings); have s := attempt_same ok x i
  refine (KL.Run.passes_iff H (KL.Run.attempt_good ok ..)).trans (not_congr (exists_congr fun X => and_congr_right' ?_))
  have c {D : Deal} {P e z E} (H : D.Holds (k.shape.mat ok) (P := P) e z) (s : Same D E k.slots k.range) : KL.Dist.Same z X ↔ ∀ a ∈ X, ∀ b ∈ X, E.vertex a / 2 ^ E.k = E.vertex b / 2 ^ E.k := by
    have v (a : Fin (k.shape.mat ok).S) : E.vertex a / 2 ^ E.k = (z.1.1 a).1 := by
      rw [← s.vertex a a.2, ← s.k, H.slot, H.sizes.1, ← (KL.Dist.slotE e).apply_symm_apply (z.1.1 a), Equiv.symm_apply_apply, show ∀ (a : ℕ) (b : Bool), (2 * a + b.toNat) / 2 = a from fun a b => by have := b.toNat_le; omega]; rfl
    simp only [KL.Dist.Same, v, Fin.val_inj]
  refine ((c H.a (s 0 (by omega))).and ((c H.b (s 1 (by omega))).and (c H.c (s 2 (by omega))))).trans ⟨fun h a m b n j l => ?_, fun h => ?_⟩
  · interval_cases j; exacts [h.1 a m b n, h.2.1 a m b n, h.2.2 a m b n]
  · exact ⟨fun a m b n => h a m b n 0 (by omega), fun a m b n => h a m b n 1 (by omega), fun a m b n => h a m b n 2 (by omega)⟩
open Classical in
theorem draw_is (s) : ∃ i, k.draw (bytesOf x) s = attempt (bytesOf x) k.shape (i * k.shape.strings) ∧ (matrixKindOf k).chosen x s = (matrixKindOf k).dealing x i := by
  have t (left) : ∀ i, tried (bytesOf x) k.shape left (i * k.shape.strings) = attempt (bytesOf x) k.shape (((List.range' i left).find? ((matrixKindOf k).Good x ·)).getD (i + left) * k.shape.strings) := by
    induction left with
    | zero => intro; rfl
    | succ n ih =>
      intro i; rw [tried, List.range'_succ, List.find?_cons]; simp only [good_iff ok]
      by_cases g : (matrixKindOf k).Good x i <;> simp only [g, if_true, if_false, decide_true, decide_false, Option.getD_some]
      rw [← Nat.succ_mul, ih, show i.succ + n = i + (n + 1) by omega]
  exact ⟨_, by rw [MatKind.draw, Shape.matrix, KL.Run.tried_one, ← mul_assoc]; exact t _ _, rfl⟩
theorem draw_same (s) : ∀ j < 3, Same ((k.draw (bytesOf x) s).deal j) ((matrixKindOf k).chosen x s j) k.slots k.range := by
  obtain ⟨i, a, b⟩ := draw_is ok x s; rw [a, b]; exact attempt_same ok x i
theorem base_eq (s) {i} (l : i < k.slots) (t) : let z := k.draw (bytesOf x) s; KL.Run.entryK k.slots z.A z.B z.C i t = baseMatrix ((matrixKindOf k).chosen x s) i t := by
  have a := draw_same ok x s 0 (by omega); have b := draw_same ok x s 1 (by omega); have c := draw_same ok x s 2 (by omega)
  simp only [KL.Run.entryK, baseMatrix, l, if_true, ← a.entry l, ← b.entry l, ← c.entry l, ← a.blocks, ← b.blocks]; rfl
omit ok in
theorem product_eq (a b m n) : (List.range' a n).product (List.range' b m) = (List.range (n * m)).map fun i => (a + i / m, b + i % m) := by
  induction n with
  | zero => simp [List.product]
  | succ n ih =>
    rw [List.range'_concat, List.product, List.flatMap_append, ← List.product, ih, Nat.succ_mul n m, List.range_add, List.map_append]; congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun i h => ?_; have h := List.mem_range.1 h
    simp only [Function.comp, mul_comm n m, Nat.mul_add_div (show 0 < m by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, one_mul, add_zero]
omit ok in
theorem seat_eq (n first) (ns : List ℕ) : ∀ pre : List ℕ, ((ns.zipIdx pre.length).flatMap fun q => (List.range' first n).product (List.range' ((pre ++ ns).take q.2).sum q.1)) =
    (List.range (n * ns.sum)).map fun i => (first + (KL.Run.seat n ns pre.sum i).1, (KL.Run.seat n ns pre.sum i).2.1) := by
  induction ns with
  | nil => simp
  | cons a ns ih =>
    intro pre; have := ih (pre ++ [a]); simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append, List.sum_append, List.sum_singleton] at this
    rw [List.zipIdx_cons, List.flatMap_cons, this, List.take_left', product_eq, List.sum_cons, mul_add, List.range_add, List.map_append, List.map_map]; swap; rfl
    congr 1 <;> refine List.map_congr_left fun i h => ?_ <;> simp [KL.Run.seat, List.mem_range.1 h]
omit ok in
theorem shelved_eq (n) (all : List (List ℕ)) : ∀ g, ((all.zipIdx g).flatMap fun p => p.1.zipIdx.flatMap fun q => (List.range' (p.2 * n) n).product (List.range' (p.1.take q.2).sum q.1)) =
    (List.range (n * (all.map List.sum).sum)).map fun i => ((KL.Run.shelved n all (g * n) i).1, (KL.Run.shelved n all (g * n) i).2.1) := by
  induction all with
  | nil => simp
  | cons ns all ih =>
    intro g; have := seat_eq n (g * n) ns []; simp only [List.length_nil, List.nil_append, List.sum_nil] at this
    rw [List.zipIdx_cons, List.flatMap_cons, this, ih, List.map_cons, List.sum_cons, mul_add, List.range_add, List.map_append, List.map_map]
    congr 1 <;> refine List.map_congr_left fun i h => ?_ <;> simp [KL.Run.shelved, List.mem_range.1 h, Nat.succ_mul]
theorem entry_eq (fit : ∀ ns ∈ k.shelves, ns.sum ≤ k.slots) (i t) : parityCheckMatrix (matrixKindOf k) x i t = k.entry (k.draw (bytesOf x)) i t := by
  have sums : 16 * ∑ j ∈ range 3, ((matrixKindOf k).dealing x 0 j).blocks = k.shape.sums := by simp only [sum_range_succ, sum_range_zero, zero_add]; rfl
  unfold parityCheckMatrix MatKind.entry MatKind.rows; dsimp only; rw [sums, show (matrixKindOf k).offsets = k.offsets from rfl]
  by_cases l : k.shape.sums ≤ t; · rw [if_pos l, if_neg (by omega)]
  rw [if_neg l]; replace l := not_le.1 l
  cases k.offsets
  · rw [if_pos (by simp), shelved_eq (matrixKindOf k).n (matrixKindOf k).groups 0]
    simp only [l, and_true, Bool.false_eq_true, if_false, List.getElem?_map, zero_mul]
    by_cases c : i < k.count
    · rw [if_pos c, List.getElem?_range (show i < (matrixKindOf k).n * ((matrixKindOf k).groups.map List.sum).sum from c)]; exact (base_eq ok x _ (KL.Run.shelved_ok _ _ _ 0 _ fit c).1.2.2 t).symm
    · rw [if_neg c, List.getElem?_eq_none (by rw [List.length_range]; exact not_lt.1 c)]; rfl
  · by_cases z : i = 0 <;> simp only [z, l, not_true, if_false, if_true, ne_eq, not_false_eq_true, Nat.lt_one_iff, and_true]
    rw [MatKind.d, sub_eq_add_neg, ← sum_neg_distrib]; refine congrArg _ (sum_congr rfl fun s _ => ?_)
    rw [show (matrixKindOf k).S = k.slots from rfl, ← sum_congr rfl fun i m => base_eq ok x s (mem_range.1 m) t]
    obtain ⟨j, a, -⟩ := draw_is ok x s; rw [a]
    have := attempt_d ok x (j * k.shape.strings) l; dsimp only at this
    exact (by omega : ∀ a b : ℤ, 2 * a = -b → -(b / 2) = a) _ _ this
theorem plane_eq (m i t) : matrixTable (matrixKindOf k) x m i t = k.plane (k.draw (bytesOf x)) m i t := by
  have dj (z : Side) : z.deal (m / 8 % 4) = z.deal (min (m / 8 % 4) 2) := by rcases m / 8 % 4 with _ | _ | n; rfl; rfl; rw [min_eq_right (by omega)]; rfl
  have F (s) : ((matrixKindOf k).chosen x s (min (m / 8 % 4) 2)).halves = k.shape.firsts (m / 8 % 4) ∧ ((matrixKindOf k).chosen x s (min (m / 8 % 4) 2)).k = (k.shape.deal (m / 8 % 4)).1 := by
    rcases m / 8 % 4 with _ | _ | n; exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by rw [min_eq_right (by omega)]; exact ⟨rfl, rfl⟩]
  have s (s) := draw_same ok x s (min (m / 8 % 4) 2) (by omega)
  have pos : 0 < k.shape.firsts (m / 8 % 4) := by
    rw [← (F 0).1, (s 0).halves]; exact Nat.mul_pos (Nat.pos_of_mul_pos_right (lt_of_lt_of_eq ok.1 (s 0).good.sizes.2.2.1)) (by omega)
  have li : i % k.slots < k.slots := Nat.mod_lt _ ok.1
  unfold matrixTable MatKind.plane; simp only [dj, (F 0).1, (F 0).2, show (matrixKindOf k).S = k.slots from rfl, show (matrixKindOf k).A = k.range from rfl]
  have h (a b c) : InHalf a b c ↔ KL.Run.inHalf a b c = true := by unfold KL.Run.inHalf InHalf; split <;> simp
  have B (s j) : ((matrixKindOf k).chosen x s j).blocks = ((matrixKindOf k).chosen x 0 j).blocks := by simp only [MatrixKind.chosen, MatrixKind.dealing, drawDealing]
  rcases m % 8 with _ | _ | _ | _ | _ | n <;> simp only [zero_add, Nat.reduceAdd]
  · exact @if_congr _ _ _ (Classical.propDecidable _) _ _ _ _ _ (by rw [(F 0).2]; exact h ..) rfl rfl
  · exact ((s _).sign _ li).symm
  · rw [(s _).vertex _ li]
  · rw [(s _).letter, (F _).1]
  · rw [(s _).block _ ((Nat.mod_lt _ pos).trans_eq (F _).1.symm), (s _).blocks, B (i / _)]
  · exact @if_congr _ _ _ (Classical.propDecidable _) _ _ _ _ _ (by rw [(F 0).2]; exact h ..) rfl rfl
omit ok in
theorem valid_iff : (matrixKindOf k).Valid ↔ k.shape.ok ∧ ∀ ns ∈ k.shelves, ns.sum ≤ k.slots := by
  have three (P : ℕ → Prop) : (∀ j < 3, P j) ↔ P 0 ∧ P 1 ∧ P 2 := ⟨fun h => ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩, fun h j l => by interval_cases j <;> tauto⟩
  simp only [MatrixKind.Valid, three, matrixKindOf, Shape.ok, MatKind.shape, MatKind.shelves, fair, spots, blocksOf, drawDealing, Set.mem_Icc, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨a, b, c, d, e, p, q, r⟩; exact ⟨⟨c.1, c.2, d.1, d.2, a, b.1, b.2, ⟨p.1.1, p.1.2, p.2⟩, ⟨q.1.1, q.1.2, q.2⟩, r.1.1, r.1.2, r.2⟩, e⟩
  · rintro ⟨⟨c, c', d, d', a, b, b', p, q, r⟩, e⟩; exact ⟨a, ⟨b, b'⟩, ⟨c, c'⟩, ⟨d, d'⟩, e, and_assoc.2 p, and_assoc.2 q, and_assoc.2 r⟩
omit ok x in
/-- **The page's matrices are the implementation's**, for all kinds, numbers and streams. -/
theorem matrices_eq (kinds) : matricesOf kinds = KL.Run.Kinds.gen kinds modulus := by
  funext n x l
  have f (e) : ((kinds.lookup e).map matrixKindOf).filter (fun K => @decide K.Valid (Classical.propDecidable _)) = (KL.Run.Kinds.find kinds e).map matrixKindOf := by
    rw [Option.filter_map, KL.Run.Kinds.find]; congr 2; funext k; simp only [Function.comp, valid_iff]
  have g {e k} (h : KL.Run.Kinds.find kinds e = some k) : k.shape.ok ∧ ∀ ns ∈ k.shelves, ns.sum ≤ k.slots := of_decide_eq_true (Option.filter_eq_some_iff.1 h).2
  unfold matricesOf KL.Run.Kinds.gen KL.Run.Kinds.plane; simp only [f]
  cases a : KL.Run.Kinds.find kinds n with
  | some k => simp only [Option.map_some, entry_eq (g a).1 x (g a).2]
  | none => cases b : KL.Run.Kinds.find kinds (n % 2 ^ 24) with
    | none => simp
    | some k => simp only [Option.map_some, Option.map_none, Option.elim_some, plane_eq (g b).1 x]
end MatricesEq
