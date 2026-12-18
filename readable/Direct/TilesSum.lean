-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A sum over the entries of a tensor in tiles is one over columns and places. -/
import Direct.TilesCut
import Direct.Alive
import Direct.Cell
noncomputable section
namespace Readable
open Direct List Function
variable {A B : Axes} {η ξ : Axis → ℕ} {a : Axis}
theorem bits_cons : bitsOfAxes (a :: A) = log2 a.size + bitsOfAxes A := rfl
theorem bits_append : bitsOfAxes (A ++ B) = bitsOfAxes A + bitsOfAxes B := by simp [bitsOfAxes]
theorem bitIndex_cons : bitIndex (a :: A) η = 2 ^ bitsOfAxes A * η a.bare + bitIndex A η := rfl
theorem bitIndex_append : bitIndex (A ++ B) η = 2 ^ bitsOfAxes B * bitIndex A η + bitIndex B η := by
  induction A with
  | nil => simp [bitIndex]
  | cons a A ih => simp only [cons_append, bitIndex, ih, bits_append]; ring
theorem bitIndex_digits [Setting] : digits.V (A.map fun a => (η a.bare, 2 ^ log2 a.size)) = bitIndex A η := by
  induction A using reverseRecOn with
  | nil => rfl
  | append_singleton A a ih => rw [bitIndex_append, ← ih]; simp [digits.V, bitIndex, bitsOfAxes]
theorem bitIndex_congr (h : ∀ v ∈ bare A, η v = ξ v) : bitIndex A η = bitIndex A ξ := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [bitIndex, bitIndex, ih fun v m => h v (mem_cons_of_mem _ m), h a.bare mem_cons_self]
theorem le_pow_log2 (n) : n ≤ 2 ^ log2 n := Nat.le_pow_clog one_lt_two n
theorem log2_power (n) : log2 (2 ^ n) = n := Nat.clog_pow 2 n one_lt_two
theorem bitIndex_lt (h : ∀ v ∈ bare A, η v < v.size) : bitIndex A η < 2 ^ bitsOfAxes A := by
  induction A with
  | nil => exact one_pos
  | cons a A ih =>
    rw [bitIndex_cons, bits_cons, pow_add]
    exact below ((h _ mem_cons_self).trans_le (le_pow_log2 _)) (ih fun v m => h v (mem_cons_of_mem _ m))
theorem bitIndex_inj (h : ∀ v ∈ bare A, η v < v.size ∧ ξ v < v.size) : bitIndex A η = bitIndex A ξ ↔ ∀ v ∈ bare A, η v = ξ v := by
  refine ⟨fun e => ?_, bitIndex_congr⟩
  induction A with
  | nil => nofun
  | cons a A ih =>
    replace h v m := h v (mem_cons_of_mem _ m)
    have x := cut_up (a := η a.bare) (bitIndex_lt fun v m => (h v m).1); have y := cut_up (a := ξ a.bare) (bitIndex_lt fun v m => (h v m).2)
    rw [← bitIndex_cons] at x y; rw [e] at x
    exact forall_mem_cons.2 ⟨x.1.symm.trans y.1, ih h (x.2.symm.trans y.2)⟩
theorem volume_filled (h : A.all (·.full)) : volume A = 2 ^ bitsOfAxes A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [all_cons, Bool.and_eq_true] at h; rw [bits_cons, pow_add, ← ih h.2, ← of_decide_eq_true (Bool.and_eq_true_iff.1 h.1).2]; rfl
theorem log2_ceil {n k : ℕ} (h : 2 ^ k < n) : log2 (ceilDiv n (2 ^ k)) + k = log2 n := by
  have pos := Nat.two_pow_pos k
  have iff j : ceilDiv n (2 ^ k) ≤ 2 ^ j ↔ n ≤ 2 ^ (j + k) := by rw [ceilDiv, Nat.div_le_iff_le_mul_add_pred pos, pow_add, mul_comm]; omega
  have lt : k < log2 n := (Nat.lt_clog_iff_pow_lt one_lt_two).2 h
  have a : log2 (ceilDiv n (2 ^ k)) ≤ log2 n - k := (Nat.clog_le_iff_le_pow one_lt_two).2 ((iff _).2 (by rw [Nat.sub_add_cancel lt.le]; exact le_pow_log2 _))
  have b : log2 n ≤ _ := (Nat.clog_le_iff_le_pow one_lt_two).2 ((iff _).1 (le_pow_log2 _))
  omega
theorem sumOn_swap (g : (Axis → ℕ) → (Axis → ℕ) → F) : sumOn A (fun η => sumOn B (g η) ξ) η = sumOn B (fun ξ => sumOn A (g · ξ) η) ξ := by
  induction B generalizing ξ with
  | nil => rfl
  | cons b B ih => simp only [sumOn, sumOn_sum, ih]
theorem sumOn_ind (n : A.Nodup) (r : ∀ v ∈ A, ξ v < v.size) {f : (Axis → ℕ) → F} :
    sumOn A (fun ζ => ind (∀ v ∈ A, ζ v = ξ v) * f ζ) η = f fun v => if v ∈ A then ξ v else η v := by
  refine .trans ?_ (sumOn_single n ξ r); congr; funext ζ; split; exacts [by rw [ind_pos ‹_›, one_mul], by rw [ind_neg ‹_›, zero_mul]]
namespace Tiled
variable (s : Tiled) (c : ℕ)
def up (η : Axis → ℕ) : Axis → ℕ := update (s.wide η) (s.cardAxis c) (s.card η)
structure Headed : Prop extends s.Fine c where
  head : s.byCard → sizes ((s.axes.take s.line).take 1) = [c]
structure Apart : Prop extends s.Headed c where
  apart : (bare (s.cardAxis c :: s.places.reverse)).Nodup
  (nodup : (s.news c ++ bare s.axes).Nodup) (pos : ∀ v ∈ s.axes, 0 < v.size)
variable {s c}
theorem Fine.bits (h : s.Fine c) : bitsOfAxes s.columns = bitsOfAxes s.above + 9 := by
  obtain ⟨O, e, k⟩ := h.columns
  rw [Tiled.columns, e, take_left' (by simp), bits_append, bits_cons, show s.pad.size = 2 ^ _ from rfl, log2_power]
  obtain ⟨rfl, k⟩ | ⟨a, low, i, full, le, lt, k⟩ := k; · omega
  rw [volume_filled full, show 512 = 2 ^ 9 from rfl, Nat.pow_le_pow_iff_right one_lt_two] at le
  have f : s.fit = 2 ^ (9 - bitsOfAxes low) := by rw [fit, i, tail_cons, volume_filled full, ← Nat.pow_div le two_pos]; rfl
  have := log2_ceil (f ▸ lt)
  rw [k, bits_append, i, bits_cons, bits_cons, f]; simp only [Axis.high, show bitsOfAxes [] = 0 from rfl]; omega
theorem card_bare : (s.cardAxis c).bare = s.cardAxis c := by unfold cardAxis; split <;> rfl
theorem long_sub : s.long <+ s.axes := filter_sublist.trans (drop_sublist ..)
theorem wide_of {v} (m : v ∈ bare s.axes) : s.wide η v = η v := if_pos m
theorem all_sub : s.front ++ s.rows ++ s.long <+ s.axes := by
  conv_rhs => rw [← take_append_drop s.line s.axes, ← take_append_drop s.byCard.toNat (s.axes.take _)]
  exact ((Sublist.refl _).append filter_sublist).append filter_sublist
theorem mem_all {v : Axis} (k : 1 < v.size) (m : v ∈ s.axes) : v ∈ s.front ++ s.rows ++ s.long := by
  rw [← take_append_drop s.line s.axes, ← take_append_drop s.byCard.toNat (s.axes.take _)] at m
  simpa only [front, rows, long, mem_append, mem_filter, k, decide_true, and_true, gt_iff_lt] using m
theorem Headed.front_eq (h : s.Headed c) : bare s.front = if s.byCard then [s.cardAxis c] else [] := by
  have := h.head; unfold front cardAxis
  cases e : s.byCard; · rfl
  revert this; obtain _ | n := s.line <;> cases s.axes <;> simp [sizes, bare, e]
theorem Headed.card_size (h : s.Headed c) : (s.cardAxis c).size = c := by
  have := h.head; unfold cardAxis
  cases e : s.byCard; · rfl
  revert this; obtain _ | n := s.line <;> cases s.axes <;> simp [sizes, e]
theorem Fine.high (h : s.Fine c) {v} (m : v ∈ s.above) : v ∈ s.long ∨ s.inWord.head! ∈ s.long ∧ v = s.inWord.head!.high s.fit ∧ 0 < s.fit ∧
    s.fit < s.inWord.head!.size ∧ v.bare ∈ s.news c := by
  obtain ⟨O, e, ⟨k, -⟩ | ⟨a, low, w, full, le, lt, k⟩⟩ := h.columns; · simp [e, ← k, m]
  refine (mem_append.1 (k ▸ m)).imp (by simp +contextual [e]) fun m => ?_
  obtain rfl := mem_singleton.1 m
  exact ⟨by simp [e, w], by simp [w], by rw [fit, w]; exact Nat.div_pos le (volume_filled full ▸ Nat.two_pow_pos _ :), by simpa [w] using lt, by simp [news, e, k, bare]⟩
theorem Fine.above (h : s.Fine c) {v} (m : v ∈ s.above) : v ∈ s.places.reverse := mem_reverse.2 <| h.places.mem_iff.2 <| mem_filter.2 ⟨by simp [m], by
  obtain m | ⟨-, rfl, pos, lt, -⟩ := h.high m; · exact (mem_filter.1 m).2
  exact decide_eq_true ((Nat.le_div_iff_mul_le pos).2 (by omega))⟩
theorem Fine.fitted [Setting] (h : s.Fine c) (f : Fitted s.axes) : Fitted s.above := fun v m => by
  obtain m | ⟨u, rfl, pos, -⟩ := h.high m; · exact f v (long_sub.subset m)
  refine forall_mem_map.2 fun x k => ⟨?_, nofun⟩
  obtain ⟨n, e⟩ := (f _ (long_sub.subset u) x k).1
  have iff {i n} : i < ceilDiv n s.fit ↔ s.fit * i < n := by rw [ceilDiv, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le pos, add_mul, mul_comm]; omega
  exact ⟨ceilDiv n s.fit, fun i lt => by rw [iff, ← e _ (iff.1 lt), maskValue, maskValue, ← mul_assoc, mul_comm x.words.step]; rfl⟩
theorem Fine.reads (h : s.Fine c) (e : ∀ v ∈ bare s.axes, η v = ξ v) : s.card η = s.card ξ ∧ s.place η = s.place ξ ∧ s.word η = s.word ξ := by
  have rows {v} (m : v ∈ s.rows) := mem_bare (all_sub.subset (mem_append_left _ (mem_append_right _ m)))
  have run q (m : q ∈ s.shared) : η q.1 = ξ q.1 := let ⟨_, m, f, _⟩ := h.shared q m; e _ (unmask (isEmpty_iff.1 (Bool.and_eq_true_iff.1 f).1) ▸ rows m)
  refine ⟨if_ctx_congr .rfl (fun b => e _ (mem_bare (head!_mem_self fun z => by rw [byCard, z] at b; cases b))) fun _ => ?_,
    bitIndex_congr (forall_mem_map.2 fun v m => if_ctx_congr .rfl (e _) fun n => if_ctx_congr .rfl (fun k => ?_) fun k => ?_), ?_⟩
  · cases z : s.shared; exacts [rfl, congrArg (· / _) (run _ z)]
  · obtain ⟨a, u, z⟩ := mem_map.1 k
    exact (h.high u).elim (fun u => (n (z ▸ mem_bare (long_sub.subset u))).elim) fun u => congrArg (· / _) (e _ (mem_bare (long_sub.subset u.1)))
  · obtain ⟨a, u, rfl⟩ := mem_map.1 ((mem_append.1 (mem_filter.1 (h.places.subset (mem_reverse.1 m))).1).resolve_right fun u => k (mem_bare u))
    obtain z | ⟨q, z⟩ := s.shared.eq_none_or_eq_some <;> rw [z] at n ⊢; · exact (n (rows u)).elim
    refine if_ctx_congr .rfl (fun _ => congrArg (· % _) (run _ z)) fun y => ?_
    rw [Option.toList_some, lookup] at n y; cases g : a == q.1 <;> rw [g] at n y; exacts [(n (rows u)).elim, (y (by rw [(h.shared q z).2.2.2.2]; rfl)).elim]
  · obtain ⟨O, l, -⟩ := h.columns
    exact congrArg (· % _) (bitIndex_congr fun v m => e v ((((sublist_append_right ..).trans (l ▸ long_sub)).map _).subset m))
namespace Apart
variable (h : s.Apart c) (r : InRange η)
include h
theorem fresh {v} (m : v ∈ s.news c) : v ∉ bare s.axes := fun k => (nodup_append.1 h.nodup).2.2 v m v k rfl
theorem card_mem (b : s.byCard) : s.cardAxis c ∈ bare s.axes :=
  (all_sub.map _).subset (by have := h.front_eq; simp only [bare] at this; simp [this, b])
theorem up_eq {v} (ne : v ≠ Model.axis "its card" c) : s.up c η v = s.wide η v := by
  by_cases e : v = s.cardAxis c; swap; · exact update_of_ne e ..
  cases b : s.byCard; · exact (ne (e.trans (if_neg (by simp [b])))).elim
  rw [e, up, update_self, wide_of (h.card_mem b), card, cardAxis, if_pos b, if_pos b]
theorem up_of {v} (m : v ∈ bare s.axes) : s.up c η v = η v := (h.up_eq fun e => h.fresh (by simp [news, e]) m).trans (wide_of m)
theorem above_cases {v} (m : v ∈ bare s.above) : v ∈ bare s.long ∨ v ∈ bare (s.above.drop (s.long.length - s.inWord.length)) := by
  obtain ⟨O, e, ⟨k, -⟩ | ⟨_, _, -, -, -, -, k⟩⟩ := h.columns <;> simp only [e, k, bare_append, mem_append] at m ⊢; · simp [m]
  exact m.imp .inl (by simp)
theorem up_above {v} (m : v ∈ bare s.above) : s.up c η v = s.wide η v := h.up_eq <| by
  rintro rfl; have := h.nodup
  exact (h.above_cases m).elim (fun m => h.fresh (by simp [news]) ((long_sub.map _).subset m)) fun m => by simp [news, m] at this
theorem run {a q} (e : s.shared = some (a, q)) : s.up c η q = η a % q.size ∧ s.card η = η a / q.size ∧ a.size = c * q.size ∧ a.bare = a ∧ q.bare = q ∧
    a ∈ bare s.rows ∧ q ∉ bare s.axes ∧ s.byCard = false := by
  obtain ⟨b, m, full, dvd, k⟩ := h.shared _ e; have := h.nodup; have q' := h.fresh (v := q) (by simp [news, e])
  have u : a.bare = a := unmask (isEmpty_iff.1 (Bool.and_eq_true_iff.1 full).1)
  refine ⟨?_, by simp [card, b, e], by rw [show q = _ from k]; exact (Nat.mul_div_cancel' dvd).symm, u, by rw [show q = _ from k], u ▸ mem_bare m, q', b⟩
  rw [h.up_eq (by rintro rfl; simp [news, e] at this), wide, if_neg q', if_neg fun m => ?_]; · simp [e]
  exact (h.above_cases m).elim (fun m => q' ((long_sub.map _).subset m)) fun m => by simp [news, m, e] at this
theorem reads_wide {v} (m : v ∈ bare s.above) (e : ∀ v ∈ bare s.long, η v = ξ v) : s.wide η v = s.wide ξ v := by
  obtain m' | m' := h.above_cases m
  · rw [wide_of ((long_sub.map _).subset m'), wide_of ((long_sub.map _).subset m'), e v m']
  obtain ⟨O, l, ⟨k, -⟩ | ⟨a, _, i, -⟩⟩ := h.columns; · simp [l, k, bare] at m'
  simp only [wide, if_neg (h.fresh (v := v) (by simp [news, m'])), if_pos m, i, head!_cons]; rw [e _ (mem_bare (by simp [l, i]))]
theorem mem_places {v} : v ∈ bare s.places.reverse ↔ (v ∈ bare (s.rows.map fun a => (s.shared.toList.lookup a).getD a) ∨ v ∈ bare s.above) ∧ 1 < v.size := by
  rw [← mem_append, ← bare_append]; simp only [bare, mem_map, mem_reverse, h.places.mem_iff, mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨a, m, e⟩ => ⟨⟨a, m.1, e⟩, e ▸ m.2⟩, fun ⟨⟨a, m, e⟩, k⟩ => ⟨a, ⟨m, by subst e; exact k⟩, e⟩⟩
theorem mem_rows {a q v} (e : s.shared = some (a, q)) : v ∈ bare (s.rows.map fun a => (s.shared.toList.lookup a).getD a) ↔ v = q ∨ v ∈ bare s.rows ∧ v ≠ a := by
  obtain ⟨-, -, -, u, u', -⟩ := h.run (η := 0) e; have m := (h.shared _ e).2.1
  have n : (bare s.rows).Nodup := (nodup_append.1 h.nodup).2.1.sublist ((((sublist_append_right ..).trans (sublist_append_left ..)).trans all_sub).map _)
  simp only [bare, map_map, mem_map, e, Option.toList_some, comp, lookup_cons, lookup_nil]
  refine ⟨fun ⟨b, k, z⟩ => ?_, fun | .inl z => ⟨a, m, by simpa [z] using u'⟩ | .inr ⟨⟨b, k, z⟩, ne⟩ => ⟨b, k, ?_⟩⟩
  · by_cases y : b = a; · exact .inl (by simp only [y, BEq.rfl, Option.getD_some] at z; exact z ▸ u')
    simp only [beq_eq_false_iff_ne.2 y, Option.getD_none] at z
    exact .inr ⟨⟨b, k, z⟩, fun x => y (inj_on_of_nodup_map n k m ((z.trans x).trans u.symm))⟩
  · rwa [beq_eq_false_iff_ne.2 fun y : b = a => ne (z ▸ y ▸ u)]
theorem news_out {v} (m : v = Model.axis "its card" c ∨ ∃ q ∈ s.shared, v = q.2) : v ∉ bare s.axes ∧ v ∉ bare s.above := by
  have a : v ∉ bare s.axes := h.fresh (by obtain rfl | ⟨q, e, rfl⟩ := m <;> simp_all [news])
  refine ⟨a, fun k => (h.above_cases k).elim (fun k => a ((long_sub.map _).subset k)) fun k => ?_⟩
  have := h.nodup; obtain rfl | ⟨q, e, rfl⟩ := m <;> simp_all [news]
theorem row_out {v} (m : v ∈ bare s.rows) : v ∉ bare s.above := fun k => by
  have n := (nodup_append.1 h.nodup).2.1.sublist (all_sub.map _); rw [map_append, map_append] at n
  exact (h.above_cases k).elim ((nodup_append.1 n).2.2 v (mem_append_right _ m) v · rfl) fun k =>
    h.fresh (v := v) (by simp [news, k]) ((all_sub.map _).subset (by simp [show v ∈ map _ _ from m]))
theorem free_iff {v} (lt : 1 < v.size) (ne : ¬(v = Model.axis "its card" c ∨ ∃ q ∈ s.shared, v = q.2)) : v ∈ bare (s.cardAxis c :: s.places.reverse) ↔
    (v ∈ bare (s.axes.take s.line) ∨ v ∈ bare s.above) ∧ ∀ q ∈ s.shared, v ≠ q.1 := by
  have rows : v ∈ bare (s.axes.take s.line) ↔ v ∈ bare s.front ∨ v ∈ bare s.rows := by
    rw [← take_append_drop s.byCard.toNat (s.axes.take _), bare_append, mem_append]; refine or_congr_right ⟨fun m => ?_, fun m => (filter_sublist.map _).subset m⟩
    obtain ⟨a, u, rfl⟩ := mem_map.1 m; exact mem_bare (mem_filter.2 ⟨u, decide_eq_true lt⟩)
  have card : v = s.cardAxis c ↔ v ∈ bare s.front := by
    rw [h.front_eq]; cases b : s.byCard; exacts [by simp [cardAxis, b, (not_or.1 ne).1], by simp]
  rw [show bare (_ :: _) = Axis.bare _ :: bare _ from rfl, mem_cons, card_bare, h.mem_places, rows, card, and_iff_left lt]
  obtain e | ⟨⟨a, q⟩, e⟩ := s.shared.eq_none_or_eq_some; · simp [e, or_assoc]
  obtain ⟨-, -, -, -, -, m, -, b⟩ := h.run (η := 0) e; have := h.row_out m
  rw [h.mem_rows e, h.front_eq, b]; by_cases v = a <;> simp_all
include r
theorem lt {v} (m : v ∈ bare s.axes) : η v < v.size := by obtain ⟨a, k, rfl⟩ := mem_map.1 m; exact r _ (h.pos a k)
theorem line (z : η s.pad = 0) : bitIndex s.columns η / 512 = bitIndex s.above (s.wide η) ∧ bitIndex s.columns η % 512 = s.word η ∧
    ∀ v ∈ bare s.above, s.wide η v < v.size := by
  obtain ⟨O, e, k⟩ := h.columns
  have sub v (m : v ∈ bare O ∨ v ∈ bare s.inWord) : v ∈ bare s.axes := (long_sub.map _).subset (by rw [e]; exact (bare_append ▸ mem_append.2 m :))
  have o : bitIndex O (s.wide η) = bitIndex O η := bitIndex_congr fun v m => wide_of (η := η) (sub v (.inl m))
  have i : bitIndex _ η < _ := bitIndex_lt fun v m => h.lt r (sub v (.inr m))
  have old v m := (wide_of (sub v (.inl m))).trans_lt (h.lt r (sub v (.inl m)))
  rw [word, columns, e, take_left' (by simp), bitIndex_append, bitIndex_cons, bits_cons, show s.pad.size = 2 ^ _ from rfl, log2_power, show η s.pad.bare = 0 from z]
  obtain ⟨k, le⟩ | ⟨a, low, w, full, le, lt, k⟩ := k
  · have := i.trans_le (Nat.pow_le_pow_right two_pos le)
    rw [k, o, Nat.sub_add_cancel le]; exact ⟨by omega, by omega, old⟩
  rw [volume_filled full, show 512 = 2 ^ 9 from rfl, Nat.pow_le_pow_iff_right one_lt_two] at le
  have f : s.fit = 2 ^ (9 - bitsOfAxes low) := by rw [fit, w, tail_cons, volume_filled full, ← Nat.pow_div le two_pos]; rfl
  have b := log2_ceil (f ▸ lt)
  have v : s.wide η (a.high s.fit).bare = η a.bare / s.fit := by
    rw [wide, if_neg (h.fresh (by simp [news, e, k, bare, Axis.bare])), if_pos (by simp [k, bare, Axis.bare]), w]; rfl
  have p : 2 ^ (9 - bitsOfAxes s.inWord + bitsOfAxes s.inWord) = 512 * 2 ^ bitsOfAxes [a.high s.fit] := by
    rw [show 512 = 2 ^ 9 from rfl, ← pow_add, w, bits_cons, bits_cons, f]; simp only [Axis.high, show bitsOfAxes [] = 0 from rfl]; congr 1; omega
  rw [p, mul_assoc, Nat.mul_add_div (by decide), Nat.mul_add_mod, k, bitIndex_append, o, bare_append, forall_mem_append]
  refine ⟨congrArg _ ?_, by simp, old, forall_mem_singleton.2 (v.trans_lt ?_)⟩
  · rw [w, bitIndex_cons, bitIndex_cons, v, f, show 512 = 2 ^ bitsOfAxes low * 2 ^ (9 - bitsOfAxes low) by rw [← pow_add, Nat.add_sub_cancel' le]; rfl,
      ← Nat.div_div_eq_div_mul, mul_zero, zero_add, (cut_up (bitIndex_lt fun v m => h.lt r (sub v (.inr (w ▸ mem_cons_of_mem _ m))))).1]
    simp [bitIndex, bitsOfAxes]
  · have x : η a.bare < a.size := h.lt r (sub _ (.inr (w ▸ mem_cons_self))); have pos : 0 < s.fit := f ▸ Nat.two_pow_pos _
    exact Nat.lt_of_succ_le ((Nat.add_div_right _ pos).ge.trans (Nat.div_le_div_right (by omega)))
theorem range_up : InRange (s.up c η) := fun v pos => by
  have above m := (h.line (r.update (v := s.pad) (Nat.two_pow_pos _)) (update_self ..)).2.2 v m
  by_cases m : v ∈ bare s.axes; · exact (h.up_of m).trans_lt (r v pos)
  by_cases m' : v ∈ bare s.above
  · exact (h.up_above m').trans_lt ((h.reads_wide m' fun w k => (update_of_ne (by rintro rfl; exact h.fresh (by simp [news]) ((long_sub.map _).subset k)) ..).symm).trans_lt (above m'))
  by_cases e : v = s.cardAxis c
  · subst e; rw [up, update_self]; rw [h.card_size] at pos ⊢
    obtain e | ⟨⟨a, q⟩, e⟩ := s.shared.eq_none_or_eq_some; · simp [card, e, mt h.card_mem m, pos]
    obtain ⟨-, x, y, -, -, k, -⟩ := h.run (η := η) e
    exact x ▸ Nat.div_lt_of_lt_mul (mul_comm c _ ▸ y ▸ h.lt r ((all_sub.map _).subset (by simp [show a ∈ map _ _ from k])))
  rw [up, update_of_ne e, wide, if_neg m, if_neg m']
  cases s.shared; · exact r v pos
  dsimp only [Option.elim]; split; exacts [by subst v; exact Nat.mod_lt _ pos, r v pos]
theorem alive [Setting] (f : Fitted s.axes) : Alive s.long η ∧
    Alive (s.axes.take s.line ++ (s.axes.drop s.line).filter (·.size = 1) ++ s.above) (s.up c η) ↔ Alive s.axes η := by
  have sub : s.axes.take s.line ++ (s.axes.drop s.line).filter (·.size = 1) ⊆ s.axes :=
    append_subset.2 ⟨take_subset .., (filter_sublist.trans (drop_sublist ..)).subset⟩
  rw [alive_append, alive_congr fun v m => h.up_of (map_subset _ sub m), alive_append]
  refine ⟨fun ⟨a, ⟨b, d⟩, _⟩ v m => ?_, fun a => ⟨a.sub long_sub.subset, alive_append.1 (a.sub sub), fun v m => ?_⟩⟩
  · have := h.pos v m; rw [← take_append_drop s.line s.axes] at m
    refine (mem_append.1 m).elim (b v) fun m => ?_
    by_cases e : v.size = 1; exacts [d v (mem_filter.2 ⟨m, decide_eq_true e⟩), a v (mem_filter.2 ⟨m, decide_eq_true (by omega)⟩)]
  obtain k | ⟨k, e, -, -, n⟩ := h.high m; · rw [h.up_of (mem_bare (long_sub.subset k))]; exact a v (long_sub.subset k)
  rw [h.up_above (mem_bare m), wide, if_neg (h.fresh n), if_pos (mem_bare m), e]
  refine forall_mem_map.2 fun x u => ?_; replace k := long_sub.subset k
  have := (f _ k x u).lower (h.lt r (mem_bare k) :) (Nat.mul_div_le _ s.fit) (a _ k x u)
  rwa [Mask.On, maskValue, ← mul_assoc, mul_comm x.words.step] at this
omit h r in
/-- The index on the shared axis, from card and run. -/
def _root_.Readable.Tiled.back (s : Tiled) (c : ℕ) (ξ : Axis → ℕ) : Axis → ℕ := s.shared.elim ξ fun q => update ξ q.1 (q.2.size * ξ (s.cardAxis c) + ξ q.2)
theorem same (r' : InRange ξ) (ok : s.byCard = false → s.shared = none → ξ (s.cardAxis c) = 0) : (∀ v ∈ bare (s.cardAxis c :: s.places.reverse), ξ v = s.up c η v) ↔
    (∀ v ∈ bare (s.front ++ s.rows), η v = s.back c ξ v) ∧ ∀ v ∈ bare s.above, ξ v = s.wide η v := by
  have one v (p : 0 < v.size) : (1 < v.size → ξ v = s.up c η v) ↔ ξ v = s.up c η v := by have := r' v p; have := h.range_up r v p; omega
  have rows v (m : v ∈ bare s.rows) : v ∈ bare s.axes := (all_sub.map _).subset (by simp [show v ∈ map _ _ from m])
  have row v (m : v ∈ bare s.rows) : (1 < v.size → ξ v = s.up c η v) ↔ η v = ξ v := by rw [one v (Nat.zero_lt_of_lt (h.lt r (rows v m))), h.up_of (rows v m), eq_comm]
  rw [show bare (_ :: _) = Axis.bare _ :: bare _ from rfl, forall_mem_cons, card_bare, bare_append, forall_mem_append, h.front_eq]
  simp only [h.mem_places, and_imp, or_imp, forall_and, ← and_assoc]
  refine and_congr ?_ (forall₂_congr fun v m => by
    rw [one v (Nat.zero_lt_of_lt ((h.line .zero rfl).2.2 v m)), h.up_above m])
  obtain e | ⟨⟨a, q⟩, e⟩ := s.shared.eq_none_or_eq_some
  · simp only [e, back, Option.elim, Option.toList_none, lookup_nil, Option.getD_none, map_id']
    refine and_congr ?_ (forall₂_congr row)
    cases b : s.byCard; exacts [by simp [up, card, b, e, ok], by simp [h.up_of (h.card_mem b), eq_comm]]
  obtain ⟨x, y, size, -, -, m, -, b⟩ := h.run (η := η) e
  have pos : 0 < q.size := Nat.pos_of_mul_pos_left (size ▸ Nat.zero_lt_of_lt (h.lt r (rows a m)))
  simp only [h.mem_rows e, or_imp, forall_and, forall_eq, one q pos, and_imp]
  rw [show s.up c η (s.cardAxis c) = _ from update_self .., x, y, b, back, e, Option.elim]
  refine ⟨fun ⟨u, w, z⟩ => ⟨nofun, fun v n => ?_⟩, fun ⟨_, z⟩ => ?_⟩
  · by_cases g : v = a; exacts [by rw [g, update_self, u, w, Nat.div_add_mod], by rw [update_of_ne g, ← row v n]; exact z v n g]
  · have := z a m; rw [update_self] at this; rw [this]
    exact ⟨(cut_up (r' q pos)).1.symm, (cut_up (r' q pos)).2.symm, fun v n g => (row v n).2 ((z v n).trans (update_of_ne g ..))⟩
omit r
theorem columns_perm : (bare (s.front ++ s.columns)).Perm (bare (s.front ++ s.pad :: s.long)) := by
  obtain ⟨O, e, -⟩ := h.columns; rw [columns, e, take_left' (by simp)]; exact (perm_middle.append_left _).map _
theorem nodup_columns : (bare (s.front ++ s.pad :: s.long)).Nodup := ((perm_middle.map _).nodup_iff).2 <| h.nodup.sublist <|
  (((((sublist_append_left ..).append_right _).trans all_sub).map _).trans (sublist_append_right ..)).cons_cons _
/-- **The sum.** -/
theorem sum_eq (cards : 0 < c) {f g : (Axis → ℕ) → F} (T : ℕ → ℕ → ℕ → F) (hf : ReadsOnly f (· ∈ bare s.long)) : let k := s.cardAxis c; let P := bare (k :: s.places.reverse)
    ReadsOnly g (· ∈ P) → (∀ ξ, InRange ξ → g ξ ≠ 0 → s.byCard = false → s.shared = none → ξ k = 0) →
    sumOn (bare (s.front ++ s.columns)) (fun η => ind (η s.pad = 0) * f η * sumOn P (fun ξ => g ξ * (ind ((s.byCard → ξ k = η k) ∧
      bitIndex s.above ξ = bitIndex s.columns η / 512) * T (ξ k) (bitIndex s.places.reverse ξ) (bitIndex s.columns η % 512))) 0) 0 =
    sumOn (bare s.axes) (fun η => f η * g (s.up c η) * T (s.card η) (s.place η) (s.word η)) 0 := by
  intro k P hg ok
  have mem : k ∈ P := by unfold P k cardAxis; split <;> exact mem_cons_self
  have n := (nodup_append.1 h.nodup).2.1.sublist (all_sub.map _); have n' := h.nodup_columns
  have pos v (m : v ∈ P) : 0 < v.size := (mem_cons.1 m).elim (fun e => by rw [e]; exact h.card_size.symm ▸ cards) fun m => (h.mem_places.1 m).2.le
  let G ξ η := ind (∀ v ∈ bare s.above, ξ v = s.wide η v) * f η * (g ξ * T (ξ k) (bitIndex s.places.reverse ξ) (s.word η))
  have reads ξ : ReadsOnly (G ξ) (· ∈ bare s.long) := fun η ζ e => by
    obtain ⟨O, l, -⟩ := h.columns
    simp only [G, hf η ζ e, word, bitIndex_congr fun v m => e v (l ▸ bare_append ▸ mem_append_right _ m), forall₂_congr fun v m => (h.reads_wide m e).congr_right]
  have cut {A : Axes} ξ (σ : Axis → ℕ) (n : (A ++ bare s.long).Nodup) (lt : ∀ v ∈ A, σ v < v.size) :
      sumOn (A ++ bare s.long) (fun η => ind (∀ v ∈ A, η v = σ v) * G ξ η) 0 = sumOn (bare s.long) (G ξ) 0 := by
    rw [sumOn_perm perm_append_comm, sumOn_append]; obtain ⟨n, -, d⟩ := nodup_append.1 n
    exact congrArg (sumOn _ · 0) (funext fun η => (sumOn_ind n lt).trans (reads ξ _ _ fun v m => if_neg (d v · v m rfl)))
  trans sumOn P (fun ξ => sumOn (bare s.long) (G ξ) 0) 0
  · simp only [← sumOn_smul]; rw [sumOn_swap]
    refine sumOn_congr .zero fun ξ r _ => ?_
    rw [append_cons, bare_append] at n'
    have r' := r.update (v := s.pad) (Nat.two_pow_pos _)
    have ne : s.pad ∉ bare s.front := fun m => h.fresh (v := s.pad) (by simp [news]) ((all_sub.map _).subset (by simp [show s.pad ∈ map _ _ from m]))
    rw [sumOn_perm h.columns_perm, append_cons, bare_append, ← cut ξ (update ξ s.pad 0) n' fun v m => r' v ?_]; swap
    · rw [bare_append, h.front_eq] at m; obtain m | m := mem_append.1 m
      exacts [pos v (by split at m <;> simp_all [k]), mem_singleton.1 m ▸ Nat.two_pow_pos _]
    refine sumOn_congr .zero fun η r'' _ => ?_
    rw [bare_append, forall_mem_append, show bare [s.pad] = [s.pad] from rfl, forall_mem_singleton, update_self]
    by_cases z : η s.pad = 0; swap; · simp [z]
    obtain ⟨a, b, d⟩ := h.line r'' z
    rw [a, b, bitIndex_inj fun v m => ⟨r v (Nat.zero_lt_of_lt (d v m)), d v m⟩, ind_and, ind_and,
      show (∀ v ∈ bare s.front, η v = update ξ s.pad 0 v) ↔ (s.byCard → ξ k = η k) by
        rw [h.front_eq] at ne ⊢; revert ne; cases s.byCard; · simp
        exact fun ne => by rw [if_pos rfl, forall_mem_singleton, update_of_ne (ne_of_not_mem_cons ne).symm, eq_comm]; simp [k]]
    simp only [G]; ring
  rw [sumOn_congr .zero (l := bare s.axes) (g := fun η => sumOn P (fun ξ => ind (∀ v ∈ P, ξ v = s.up c η v) *
    (f η * (g ξ * T (ξ k) (bitIndex s.places.reverse ξ) (s.word η)))) 0) fun η r _ => ?_, sumOn_swap (A := bare s.axes)]; swap
  · rw [sumOn_ind h.apart fun v m => h.range_up r v (pos v m), hg _ _ fun v m => if_pos m, mul_assoc]
    refine congrArg₂ (fun a b => f η * (_ * T a b _)) (.symm ((if_pos mem).trans (show s.up c η k = _ from update_self ..))) (bitIndex_congr fun v m => .symm ?_)
    exact (if_pos (mem_cons_of_mem _ m)).trans (update_of_ne (by rintro rfl; exact (nodup_cons.1 h.apart).1 (show Axis.bare _ ∈ _ from card_bare.symm ▸ m)) ..)
  refine sumOn_congr .zero fun ξ r _ => ?_
  by_cases z : g ξ = 0; · simp [G, z, sumOn_zero]
  rw [show map _ _ = _ from bare_append] at n
  rw [← cut ξ (s.back c ξ) n fun v m => ?_, sumOn_live .zero (n.filter _) ((nodup_append.1 h.nodup).2.1.filter _) fun v ne => ?_]
  · exact sumOn_congr .zero fun η r' _ => by rw [h.same r' r (ok ξ r z), ind_and]; simp only [G]; ring
  · rw [← bare_append]; refine ⟨fun m => (all_sub.map _).subset m, fun m => ?_⟩
    obtain ⟨a, u, rfl⟩ := mem_map.1 m; exact mem_bare (mem_all (by have := h.pos a u; dsimp only at ne; omega) u)
  have := h.lt r ((((sublist_append_left ..).trans all_sub).map _).subset m)
  obtain e | ⟨⟨a, q⟩, e⟩ := s.shared.eq_none_or_eq_some <;> simp only [back, e, Option.elim]; · exact this
  by_cases y : v = a; swap; · rwa [update_of_ne y]
  have size := (h.run (η := 0) e).2.2.1
  subst y; rw [update_self, size]
  exact below (h.card_size ▸ r k (pos k mem) :) (r q (Nat.pos_of_mul_pos_left (size ▸ Nat.zero_lt_of_lt this)))
end Apart
end Tiled
end Readable
