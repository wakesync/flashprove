-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The term on e comes to one point on rows and keys. -/
import Chain.SquaresMath
import Direct.StageChainBits
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
variable [Setting] [M : Far] {e : OnEnds.V} {onKey : ArrV} {s : Reduced.V}
omit M in
theorem held_at {shape is} (u : Values) (h : List.Forall₂ (· < ·) is shape) : KL.clip (tops shape) u is = u is :=
  KL.clip_in _ (List.forall₂_map_right_iff.2 (h.imp fun _ _ => Nat.le_sub_one_of_lt))
theorem makes_onPairs (f : Framed) : Makes (onPairs.V e onKey s) fun x => ∀ B, ∑ i ∈ range layers, x.term (B i) i =
    Reduced.coef.V s 0 * ∑ q ∈ range (bands ^ 2), eqAtV s.points[0]! q * e.bySquare onKey (pairsOf B) q := by
  unfold onPairs.V; extract_lets within onHead inStrip onRows above
  obtain ⟨two, len, more, many, up⟩ : 2 ^ log2 within = within ∧ stripLength = within * g ∧ within ≠ 1 ∧ bands / within ≠ 1 ∧ bands ≠ 1 ∧ within ∣ bands := by
    rcases strip_sizes f with a | a <;> rcases band_sizes f with b | b <;> simp only [within, a, b] <;> decide +kernel
  have pos : 0 < within := two ▸ Nat.two_pow_pos _
  refine Makes.require.bind fun _ k => ?_; replace k := (of_decide_eq_true k).1
  simp only [List.splitAt_eq]; set band := s.points[0]!.drop (log2 bands); set block := s.points[0]!.take (log2 bands)
  have strip name r u : ∃ y : LeafV, inStrip name r u = pure y ∧ ∀ i < stripLength, y [i] = eqAtV (r.take (log2 within)) (i / g) * u (i % g) := by
    obtain ⟨y, a, -, b⟩ := eqArray_eq (r.take (log2 within)) (more · |>.elim)
    refine ⟨_, by simp only [inStrip, a]; rfl, fun i m => (held_at _ (.cons m .nil)).trans ?_⟩
    simp only [onFirst, onNone, mul_assoc]; rw [sum_split (len ▸ m), b _ (Nat.div_lt_of_lt_mul (mul_comm within g ▸ len ▸ m))]
  choose leaf made val using strip
  have cut a {m} (h : m < g) : (g * a + m) % stripLength < stripLength ∧ (g * a + m) % stripLength / g = a % within ∧
      (g * a + m) % stripLength % g = m ∧ (g * a + m) / stripLength = a / within := by
    rw [len, mul_comm within, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ← Nat.div_div_eq_div_mul, (cut_up h).1]
    exact ⟨Nat.mod_lt _ (Nat.mul_pos (by omega) pos), rfl, (cut_up h).2, rfl⟩
  have split r a : eqAtV (r.drop (log2 within)) (a / within) * eqAtV (r.take (log2 within)) (a % within) = eqAtV r a := by
    rw [mul_comm, ← eqAtV_split _ _ (two.symm ▸ Nat.mod_lt a pos), two, Nat.div_add_mod]
  obtain ⟨n, hn⟩ : ∃ n, M.setting.pushes = n + 2 ∧ n = if isTotal then 64 else 0 := ⟨_, by unfold KL.Far.Setting.pushes; split <;> rfl, rfl⟩
  let τ m i l := ∑ h ∈ range 2, e.t [m, i, l, h] * e.onHalf h
  refine .bind (Q := fun t => ∀ i < n + 2, ∀ l < 2, ∀ m < g, t [i, l, m] = τ m i l)
    (.pure fun _ a _ b _ c => held_at _ (.cons (hn.1 ▸ a) (.cons b (.cons c .nil)))) fun t ht => ?_
  obtain ⟨onBand, a₁, -, b₁⟩ := eqArray_eq band (up.1 · |>.elim); obtain ⟨onBlock, a₂, -, b₂⟩ := eqArray_eq block (up.1 · |>.elim)
  obtain ⟨onStrip, a₃, -, b₃⟩ := eqArray_eq (band.drop (log2 within)) (many · |>.elim)
  obtain ⟨onKeys, a₄, -, b₄⟩ := eqArray_eq (block.drop (log2 within)) (many · |>.elim)
  simp only [made, List.mapM_pure, pure_bind, hn.1, List.range_succ_eq_map, List.map_cons, List.map_map, a₁, a₂, a₃, a₄, onRows, V.define]
  have fin (x : OnPairs.V) (upper : LeafV) (U : ∀ m < g, ∀ j < g, upper [m, j] = if m < j then 1 else 0)
      (same : x.onHead = onHead ∧ x.onStrip = onStrip ∧ x.onKeyStrip = onKeys ∧ x.onKey = leaf "on keys" block (onKey [·]))
      (rows : ∀ i < stripLength, ∀ T, (∀ j < n + 2, leaf "on rows" band (t [j, 0, ·]) [i] = T j) → WeighsRow x i T)
      (later : x.onLater [] = ∑ b ∈ range bands, ∑ m ∈ range g, onBand [b] * onBlock [b] * KL.clip (tops [g]) (onFirst fun m => onNone
        (∑ j ∈ range g, upper [m, j] * onKey [j] * ((M.setting.apart : ℤ) * t [0, 0, m] + t [0, 1, m]))) [m]) (B) :
      ∑ i ∈ range layers, x.term (B i) i = Reduced.coef.V s 0 * ∑ q ∈ range (bands ^ 2), eqAtV s.points[0]! q * e.bySquare onKey (pairsOf B) q := by
    have lt {a} (h : a < bands) := Nat.div_lt_div_of_lt_of_dvd up.2 h
    rw [sum_congr rfl fun i _ => term_eq f (u := eqAtV band) (v := eqAtV block) (y := (onKey [·])) (t := τ) (fun a h m l => ⟨_, rows _ (cut a l).1 _
      fun j c => by rw [val _ _ _ _ (cut a l).1, (cut a l).2.1, (cut a l).2.2.1, ht j c 0 two_pos m l], by rw [same.2.1, (cut a l).2.2.2, b₃ _ (lt h), split]⟩)
      (fun a h m l => by simp only [OnPairs.V.keyWeight, same, val _ _ _ _ (cut a l).1, cut a l, b₄ _ (lt h), ← mul_assoc, split])
      (later.trans (sum_congr rfl fun b h => sum_congr rfl fun m l => ?_)), same.1, sum_heads f, sq, sum_digits]
    · simp only [OnEnds.V.bySquare, τ, weighed_sum, mul_sum, sum_comm (t := range M.cards) (s := range bands), sum_comm (t := range units) (s := range bands)]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun a _ => sum_comm.trans (sum_congr rfl fun b h => ?_)
      rw [mem_range] at h; have := eqAtV_split s.points[0]! a (k ▸ h); rw [← k] at this
      rw [sum_comm, this, sum_comm (s := range 2)]
      refine sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
      simp only [cut_up h]; ring
    rw [mem_range] at h l; rw [b₁ b h, b₂ b h, held_at _ (.cons l .nil), onFirst, onNone, ht 0 (by omega) 0 two_pos m l, ht 0 (by omega) 1 one_lt_two m l, Int.cast_natCast]
    exact congrArg _ (sum_congr rfl fun j c => by rw [U m l j (mem_range.1 c)])
  have upper : Makes (dense.V [g, g] (indicator (g * g) fun i => i / g < i % g)) fun y => ∀ m < g, ∀ j < g, y [m, j] = if m < j then 1 else 0 :=
    makes_given_dense.mono fun y h m a j b => by
      have : g * m + j < g * g := by nlinarith
      rw [h.2 _ (.cons (Nat.le_sub_one_of_lt a) (.cons (Nat.le_sub_one_of_lt b) .nil))]
      simp [KL.flat, KL.volume, tops, indicator, Nat.sub_add_cancel (Nat.zero_lt_of_lt a), mul_comm m, this, cast_signed, cut_up b]
  cases d : isTotal <;> simp only [d, if_true, if_false, Bool.false_eq_true, Bool.not_true, Bool.not_false] at hn ⊢ <;>
    refine upper.bind fun y U => .pure (fin _ y U ⟨rfl, rfl, rfl, rfl⟩ (fun i m T h => ?_) rfl) <;> have at' u : KL.clip [stripLength - 1] u [i] = u [i] := held_at u (.cons m .nil)
  · refine ⟨h 1 (by omega), ?_, ?_, ?_⟩ <;> simp [d, at', onFirst, onNone, h, hn, onRung, upward, above]
  refine ⟨h 1 (by omega), (if_pos d).mpr fun l u => (held_at _ (.cons u (.cons m .nil))).trans ?_, ?_, (at' _).trans ?_⟩
  · simp only [onFirst, onNone, Sumcheck.sum_mapIdx]
    rcases l with _ | _ | l <;> simp (disch := omega) [hn, onRung, upward, h, if_pos, List.getElem?_zipWith, List.getElem?_range, List.getElem?_cons_zero]
  · exact List.ext_getElem (by simp [hn, d]) fun j a _ => by simp [hn] at a; simp (disch := omega) [d, h]
  · simp only [onFirst, onNone, Sumcheck.sum_mapIdx, h 1 (by omega), hn.1]
    refine congrArg₂ _ (by rw [← h 1 (by omega)]) (sum_congr (by simp) fun l u => congrArg _ ?_)
    rw [mem_range] at u; cases l <;> simp (disch := omega) [upward, h, List.getElem?_range, List.getElem?_cons_zero]
theorem squares_sum {T : Tiling} (fine : T.Fine) (full : perPage * T.pages ≤ T.tiles.length) {square : LeafV} (picks : ∀ i < T.tiles.length,
    ∀ q < bands ^ 2 + 1, square [i, q] = if q = (T.tiles.map (·.elim (bands ^ 2) fun (a, b) => bands * a + b)).toArray.getD i 0 then 1 else 0) (c) (u : ℕ → 𝔽) (P) :
    c * ∑ tile ∈ range perPage, ∑ j ∈ range g, u tile * onKey [j] * e.byPlace T P (g * tile + j) = ∑ q ∈ range (bands ^ 2),
      (∑ page ∈ range T.pages, ∑ tile ∈ range perPage, square [perPage * page + tile, q] * c * e.onPage page * u tile) * e.bySquare onKey P q := by
  simp only [sum_mul, sum_comm (s := range (bands ^ 2)), OnEnds.V.byPlace, Tiling.rows, mul_sum, sum_comm (t := range T.pages)]
  refine sum_congr rfl fun page a => sum_congr rfl fun tile b => ?_
  have cut {j} (m : j ∈ range g) := cut_up (a := tile) (mem_range.1 m)
  have lt : perPage * page + tile < T.tiles.length := by have := mem_range.1 a; have := mem_range.1 b; nlinarith
  rw [sum_congr (s₁ := range (bands ^ 2)) rfl fun q m => by rw [picks _ lt q (Nat.lt_succ_of_lt (mem_range.1 m))]]
  simp +contextual only [Pairs.linked, Tiling.pair, cut, List.getElem?_eq_getElem lt, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  cases k : T.tiles[perPage * page + tile]; · simpa using (sum_eq_zero fun q m => by erw [if_neg (mem_range.1 m).ne]; simp).symm
  obtain ⟨x, y⟩ := tile_lt (fine _ (k ▸ List.getElem_mem lt))
  simp only [mul_assoc, Option.join_some, Option.map_some, Option.elim_some, Option.getD_some]; erw [sum_tied (by nlinarith)]
  simp only [OnEnds.V.bySquare, cut_up y, mul_sum, sum_comm (s := range g) (t := range M.cards), sum_comm (s := range g) (t := range units),
    sum_comm (s := range g) (t := range 2)]
  iterate 5 refine sum_congr rfl fun _ _ => ?_
  ring
variable [Walk] {I : Order} {lucky : Prop}
omit M in
theorem go_bind {α β} {m : OV α} {k : α → OV β} {w Q} (h : go (fromO m) w fun a w' => go (fromO (k a)) w' Q) : go (fromO (m >>= k)) w Q := Walk.bind h
/-- **The link**, first part. -/
theorem go_link (Φ : Floor I lucky) (Ψ : Moves I) (f : Framed) {T : Tiling} (fine : T.Fine) (full : perPage * T.pages ≤ T.tiles.length)
    {rs K w} {r : Rider} (h : I K w fun θ => r θ + e.term T (pairsIn rs θ)) : go (fromO (link.V T rs e)) w fun x w' =>
      I K w' fun θ => r θ + ∑ i ∈ range layers, x.term (rs.map (·.bits θ))[i]! i := by
  have pages : page = perPage * g := by rcases band_sizes f with b | b <;> simp [b, page]
  unfold link.V toSquares.V
  refine go_bind (go_bind (Walk.mono (Ψ (r := r) (by simp [Summand.dense.V]) (same_rider h fun θ => ?_)) fun _ _ k => go_bind (Walk.mono k ?_)))
  · simp [totals, Summand.V.total, Summand.dense.V, stacked, List.range_succ, onFirst, onNone, OnEnds.V.term, pages, sum_digits]
  rintro ⟨_, _ | ⟨u, _ | _⟩, _⟩ w ⟨-, h⟩; rotate_right; iterate 2 exact Walk.fail
  refine go_bind (Walk.mono (Φ.quiet makes_given_pick h) fun square w ⟨picks, h⟩ =>
    go_bind (Walk.pure (go_bind (Walk.mono (Ψ (r := r) (by simp [Summand.dense.V]) (same_rider h fun θ => ?_)) fun _ _ k => go_bind (Walk.mono k ?_)))))
  · refine congrArg _ (.trans ?_ (.trans (squares_sum fine full picks (Reduced.coef.V u 0) (Reduced.eq.V u 0) (onKey := u.weights[1]!) (e := e) (pairsIn rs θ)) ?_))
    · simp [rests, Summand.V.rest, Summand.dense.V, stacked, List.range_succ, Reduced.eq.V, Reduced.coef.V]
    simp only [totals, Summand.V.total, Summand.dense.V, stacked]
    simpa using sum_congr rfl fun q m => by erw [held_at _ (.cons (mem_range.1 m) .nil)]; rfl
  rintro ⟨p, _ | ⟨s, _ | _⟩, _⟩ w ⟨⟨-, moved⟩, h⟩; rotate_right; iterate 2 exact Walk.fail
  refine Walk.pure (Walk.mono (Φ.quiet (makes_onPairs f) h) fun x _ q => same_rider q.2 fun θ => ?_)
  obtain ⟨left, within, -⟩ := (List.forall₂_cons.1 moved).1
  have eq j (m : j ∈ range (bands ^ 2)) : eqAtV s.points[0]! j = s.weights[0]! [j] := by
    rw [(left.weights 0 one_pos).2 j (mem_range.1 m), left.points]
    exact @Sumcheck.eqAtV_point _ strict _ _ (fun a m => within.1 a (List.mem_append_left _ m)) j
  rw [q.1, sum_congr rfl fun j m => by rw [eq j m]]
  simp [rests, Summand.V.rest, Summand.dense.V, stacked, Reduced.coef.V, Reduced.eq.V]
  exact .inl rfl
end Readable.Chain
