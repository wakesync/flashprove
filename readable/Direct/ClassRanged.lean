-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sets on tiles are sets on tensors. -/
import Direct.ClassTidy
import Direct.TilesSum
import Protocol.Hiding.ClassProof
noncomputable section
namespace Readable.Menu.Wording
open Direct List Once
open Finset (sum_congr)
theorem le_most {is ns} (h : InBox is ns) (a : KL.Lots.Num) : a.val is ≤ most ns a := by
  induction a with
  | digit j => exact getD_le h j
  | num => rfl
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a => exact Nat.mul_le_mul_left _ a
  | div _ _ a => exact Nat.div_le_div_right a
  | mod _ c a => rw [most]; split; exacts [(Nat.mod_le ..).trans a, Nat.le_pred_of_lt (Nat.mod_lt _ (by omega))]
theorem apart_inj : ∀ {l m is js a b}, apart m l → InBox is (l.map (·.2)) → InBox js (l.map (·.2)) → a ≤ m → b ≤ m →
    a + (l.zipWith (·.1 * ·) is).sum = b + (l.zipWith (·.1 * ·) js).sum → a = b ∧ is = js
  | [], _, _, _, _, _, _, .nil, .nil, _, _, e => ⟨e, rfl⟩
  | q :: _, m, i :: _, j :: _, a, b, h, .cons u u', .cons v v', x, y, e => by
    obtain ⟨h, k⟩ := of_decide_eq_true h
    obtain ⟨e, rfl⟩ := apart_inj k u' v' (Nat.add_le_add x (Nat.mul_le_mul_left _ (Nat.le_pred_of_lt u)))
      (Nat.add_le_add y (Nat.mul_le_mul_left _ (Nat.le_pred_of_lt v))) (by rwa [add_assoc, add_assoc])
    obtain rfl : i = j := h.elim (fun _ => by dsimp only at u v; omega) fun _ => by
      rcases lt_trichotomy i j with c | c | c <;> first | exact c | nlinarith
    exact ⟨by omega, rfl⟩
theorem below_ceil {i n k : ℕ} (h : i < ceilDiv n k) : k * i < n := by
  rcases k with _ | k; · simp [ceilDiv] at h
  have := (Nat.le_div_iff_mul_le k.succ_pos).1 h; rw [Nat.succ_mul, mul_comm, Nat.succ_eq_add_one] at this; omega
theorem bit_prod {l : List Direct.F} (h : ∀ a ∈ l, Bit a) : Bit l.prod :=
  prod_induction _ (fun _ _ a b => idem.1 ((idem.2 a).mul (idem.2 b))) (.inr rfl) h
variable [Setting] {w : Wording} {u : Direct.Values} {T : Tree} {x : Area} {sets : String → Option Values}
theorem live_bit {s : Tiled} {c} (fine : s.Fine c) (f : Fitted s.axes) (h : apart 0 (live s).axes) (y) : Bit (liveTiles.V s [y]) := by
  have fit q (m : q ∈ spans s) : ∀ k ∈ q.1.masks, k.Fits q.1.size := by
    obtain ⟨q, k, rfl⟩ := mem_map.1 m; clear m; obtain m | m := mem_append.1 k; swap
    · obtain ⟨a, i, rfl⟩ := mem_map.1 m; exact f a (mem_filter.1 i).1
    obtain m | m := mem_append.1 (mem_filter.1 (fine.places.subset (of_mem_zip m).1)).1; swap; · exact fine.fitted f _ m
    obtain ⟨a, m, e⟩ := mem_map.1 m; dsimp only; rw [← e]
    cases k : s.shared.toList.lookup a; · exact f a (mem_of_mem_take (mem_of_mem_drop (mem_filter.1 m).1))
    obtain ⟨_, _, k, -⟩ := lookup_eq_some_iff.1 k
    exact fun z i => nomatch (congrArg (z ∈ ·.masks) (fine.shared (a, _) (Option.mem_toList.1 (k ▸ mem_append_right _ (.head _)))).2.2.2.2).mp i
  rw [live_eq]; rw [live] at h; generalize spans s = l at *
  by_cases e : ∃ is, InBox is (l.map fun q => ceilDiv q.1.size q.2.2) ∧ y = (l.zipWith (fun q i => 2 ^ (q.2.1 - s.tile) * i) is).sum; swap
  · exact .inl ((overAll_congr fun is b => by rw [if_neg fun k => e ⟨is, b, k⟩, zero_mul]).trans (overAll_zero _))
  obtain ⟨is, b, rfl⟩ := e
  rw [overAll_congr fun js k => (mul_comm ..).trans (congrArg _ (show _ = V.sameAll js is from if_congr ⟨fun e => (apart_inj h (by rwa [map_map]) (by rwa [map_map])
    le_rfl le_rfl (by simpa [zipWith_map_left] using e.symm)).2, fun e => e ▸ rfl⟩ rfl rfl)), overAll_same, if_pos b]
  refine bit_prod (forall_mem_flatMap.2 fun q m => forall_mem_map.2 fun k a => ?_)
  have lt : q.2 < ceilDiv q.1.1.size q.1.2.2 := (forall₂_iff_zip.1 (forall₂_map_right_iff.1 b).flip).2 m
  rw [(fit _ (of_mem_zip m).1 k a).value (below_ceil lt), ind]
  split; exacts [.inr rfl, .inl rfl]
theorem entry_among (f : w.areaFits T x) (cards : Setting.parameters.cards = 8) (h : 0 < x.tile → x.Labelled ∧ x.Counted T) (g : Ranged T sets u x) {q r card place e}
    (m : q ∈ T.on x) (own : r ∈ setOf sets q.1) (z : r.least ≤ 0 ∧ 0 ≤ r.most) (bit : 0 < x.tile → ∀ y, Bit (liveTiles.V q.1 [y]))
    (lt : card < 8 ∧ place < 2 ^ q.1.bits ∧ e < 512) : Among r.least r.most (x.entry (T.tiles.cell u card · · e) q.1.bits q.2 place) := by
  have ⟨pl, _, on, ⟨one, few, fewer⟩, a⟩ := of_decide_eq_true f
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem m
  replace g := g (_, i) (mem_zipIdx_iff_getElem?.2 (getElem?_eq_getElem hi)) r own
  have is : x.tensors[i]! = ((T.on x)[i].1.bits, (T.on x)[i].2) := by simp [on, hi, Prod.map]
  have idx : (x.tensors.map (·.2)).idxOf (T.on x)[i].2 = i := by simpa [on] using one.idxOf_getElem i (by simpa [on])
  have len : i < x.tensors.length := by simpa [on]
  generalize (T.on x)[i] = q at *; unfold Area.entry; split_ifs at a ⊢ with c
  · have := g ((x.starts.1.lookup q.2).get! + place) (by have := a.2 q m; simp only [Area.tiles, c, a.1, pl]; omega) (by simp [Area.mark, c, is, lt.2.1]) card (cards ▸ lt.1) e (by simpa [c] using lt.2.2)
    simpa [Area.inTile, c, Nat.div_eq_of_lt lt.2.2, Nat.mod_eq_of_lt lt.2.2] using this
  have pos := Nat.pos_of_ne_zero c; obtain ⟨l, n⟩ := h pos
  have le : q.1.bits ≤ x.bits := bits_le (on ▸ mem_map_of_mem (f := Prod.map _ id) m)
  have hot t (k : t < x.tiles) := (l t k).1 i len
  obtain ⟨y, k⟩ := one_hot (f := x.holds q.1.bits q.2 (place / 2 ^ x.tile)) (fun t k => idem.1 ((idem.2 (idx.symm ▸ hot t k)).mul
      (Finset.prod_induction _ _ (fun _ _ => .mul) .one fun b j => idem.2 (((l t k).2.2 b (by have := Finset.mem_range.1 j; omega)).1 _ (Nat.mod_lt _ two_pos)))))
    ((counted_iff (l.padded (few.trans (by decide))) pos one on).1 n q m _ (Nat.div_lt_of_lt_mul (lt.2.1.trans_le
      ((Nat.pow_le_pow_right two_pos le_add_tsub).trans_eq (pow_add ..)))) ▸ bit pos _) (fewer.trans (by decide))
  rw [sum_congr rfl fun t j => by rw [k t (Finset.mem_range.1 j)]]
  have zero : Among r.least r.most 0 := ⟨0, z.1, z.2, Int.cast_zero.symm⟩
  rcases y with _ | t; · simpa using zero
  simp only [Option.some.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range]; split; swap; · exact zero
  have := g t ‹_› (by
    rw [Area.mark, if_pos pos]; exact (hot t ‹_›).resolve_left fun e => by simpa [Area.holds, idx, e] using k t ‹_›) card (cards ▸ lt.1) _
    (two (Nat.mod_lt place (Nat.two_pow_pos _)) lt.2.2)
  rwa [Area.inTile, Nat.mul_add_mod, Nat.mul_add_div (by decide), Nat.mod_eq_of_lt lt.2.2, Nat.div_eq_of_lt lt.2.2] at this
omit [Setting] in
theorem sum_one {α} {l : List α} {f : α → List (ℕ × ℕ)} (one : (l.flatMap (f · |>.map (·.2))).Nodup) {x q} (m : x ∈ l) (k : q ∈ f x) (g : α → ℕ × ℕ → Direct.F) :
    (l.map fun x => (((f x).filter (·.2 = q.2)).map (g x)).sum).sum = g x q := by
  have none {y n} (h : n ∉ (f y).map (·.2)) : (f y).filter (·.2 = n) = [] := filter_eq_nil_iff.2 fun z a b => h (mem_map.2 ⟨z, a, of_decide_eq_true b⟩)
  induction l with
  | nil => cases m
  | cons y l ih =>
    obtain ⟨a, b, c⟩ := nodup_append.1 one
    rw [map_cons, sum_cons]; obtain rfl | m := mem_cons.1 m; swap
    · rw [ih b m, none fun e => c _ e _ (mem_flatMap.2 ⟨x, m, mem_map_of_mem k⟩) rfl]; simp
    rw [sum_eq_zero (l := l.map _) (forall_mem_map.2 fun y n => by rw [none fun e => c _ (mem_map_of_mem k) _ (mem_flatMap.2 ⟨y, n, e⟩) rfl]; rfl), add_zero,
      filter_congr (q := (· = q)) fun z n => by simpa using ⟨inj_on_of_nodup_map a n k, congrArg _⟩, filter_eq, count_eq_one_of_mem (a.of_map _) k]
    simp
/-- **A tensor with sets keeps its range.** -/
theorem tensor_among {trees within} (h : Neat trees within sets u) (m : T ∈ trees) (f : ∀ x ∈ T.areas, w.areaFits T x) (fine : T.Fine) (fits : T.fits)
    (cards : Setting.parameters.cards = 8) {j axes cut name bits two} (c : w.shapeFits T j axes cut) (d : piecesFit sets T j axes (setsOf name bits two))
    (some : setsOf name bits two ≠ []) (fit : Fitted axes) {η} (r : InRange η) :
    Among (weightRange name bits).1 (weightRange name bits).2 (T.tensor u [j, index (Readable.bare axes) η]) := by
  obtain ⟨-, head, each⟩ := of_decide_eq_true c; obtain ⟨lt, d, z⟩ := of_decide_eq_true d; replace d := d some
  rw [Tree.tensor, getElem!_cons_zero, getElem!_cons_succ, getElem!_cons_zero, head,
    unflat_index r (by rw [volume_bare]; exact prod_pos (forall_mem_map.2 fun a m => (each a m).1)), ← funext (digit_val _), Tree.entry]
  have box : InBox ((Readable.bare axes).map η) (sizes axes) := by
    rw [Readable.bare, map_map, sizes, InBox, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]; exact fun a m => r a.bare (each a m).1
  generalize hξ : (fun v => KL.Lots.Num.val _ _) = ξ
  have one q (k : q ∈ T.pieces j) y (e : (setOf sets q.1).map (fun r => (r.least, r.most)) = .some y) (z : y.1 ≤ 0 ∧ 0 ≤ y.2) :
      Among y.1 y.2 (T.tiles.tile u q.2 (q.1.card ξ) (q.1.place ξ) (q.1.word ξ)) := by
    obtain ⟨own, o, rfl⟩ := Option.map_eq_some_iff.1 e; have i := (mem_filter.1 k).1
    obtain ⟨x, a, b⟩ := mem_map.1 ((of_decide_eq_true fits).2.2 q i).1
    have ax : q.1.axes = axes := by
      have := mem_filter.1 (head!_mem_self (ne_nil_of_mem k))
      rw [fine.same q i _ this.1 ((of_decide_eq_true (mem_filter.1 k).2).trans (of_decide_eq_true this.2).symm)]; exact head
    have on : q ∈ T.on x := mem_filter.2 ⟨i, decide_eq_true b.symm⟩
    replace b : (q.1.bits, q.2) ∈ x.tensors := fine.on x a ▸ mem_map_of_mem (f := Prod.map _ id) on
    rw [Tiles.tile, Tiles.read, sum_one fine.fits.2 a b fun x y => x.entry _ y.1 _ _]
    refine entry_among (f x a) cards (fun pos => ⟨h.bits.labels x (mem_flatMap.2 ⟨T, m, mem_filter.2 ⟨a, decide_eq_true pos⟩⟩), h.tiles T m x a pos⟩)
      (h.rows T m x a) on o z (fun pos => live_bit (fine.each q i).1 (ax ▸ fit) ?_) ⟨?_, ?_, Nat.mod_lt _ (by decide)⟩
    · have := (of_decide_eq_true (f x a)).2.2.2.2; rw [if_neg pos.ne'] at this; exact (this.2 q on).1
    · rw [← hξ, ← card_val]; exact (le_most box _).trans_lt (lt q k).1
    · rw [← hξ, Tiled.place, ← wide_val, ← address_val]; exact (le_most box _).trans_lt (lt q k).2
  unfold setsOf at d z some; generalize weightRange name bits = y at *; generalize T.pieces j = l at *
  dsimp only at d z some; split_ifs at d z some with _ _ k <;> try exact absurd rfl some
  · obtain ⟨q, rfl, e⟩ := map_eq_singleton_iff.1 d; obtain ⟨e, s⟩ := Prod.mk.inj e
    simpa [s] using one q (.head _) _ e (z _ (.head _))
  obtain ⟨q, _, rfl, e, d⟩ := map_eq_cons_iff.1 d; obtain ⟨q', rfl, e'⟩ := map_eq_singleton_iff.1 d; obtain ⟨e, s⟩ := Prod.mk.inj e; obtain ⟨e', s'⟩ := Prod.mk.inj e'
  obtain ⟨a, a1, a2, a3⟩ := one q (.head _) _ e (z _ (.head _)); obtain ⟨b, b1, b2, b3⟩ := one q' (.tail _ (.head _)) _ e' (z _ (.tail _ (.head _)))
  exact ⟨a + 2 ^ 16 * b, by dsimp only at *; omega, by dsimp only at *; omega, by simp [s, s', a3, b3]⟩
end Readable.Menu.Wording
