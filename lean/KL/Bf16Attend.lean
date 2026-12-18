-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Attend.lean: the exact function's attention is forced. -/
import KL.Bf16Words
import KL.Bf16Store
import KL.Bf16Decay
set_option exponentiation.threshold 900
namespace KL.Bf16
open Finset Function Spec Nemotron Dy
open Ints (Here Near atKey later_names largest)
open Nemotron.Axis (keyspan tile)
variable {W L : World} {e : Env} {B : Batch} {Z : Frame} {a s t i : ℕ} {S : Starts} {w : Layer} {x : Dy}

theorem stored {c : Site} (h : (c.rules x).At L e) (m : c.entry ∈ entries := by exact List.mem_of_getElem? (i := 0) rfl) (k : c.entry.shape = .store ∧ c.first + c.entry.width ≤ c.width := by exact ⟨rfl, le_rfl⟩) :
    c.value.val L e = nearest (x.val L e) := have ok := (entries_ok _ m).1; have l := Site.loose ok k.2 h; (l.2.2.1 (by simp [Site.outs, k.1])).trans (l.1.store k.1 ok)
/-- The long world has the numbers w of layer i, but for the sources. -/
structure Basis (Z : Frame) (B : Batch) (W L : World) (i : ℕ) (w : Layer) : Prop where
  sizes : Z.ok B
  long : Beside (longData Z B) W L
  weights : ∀ q ∈ (shapes Z i).filter (·.1 ≠ "sources"), ∀ e, Ok e → (weights i q.1 q.2).val L e = w q.1 (vals e q.2)
/-- The worlds have all the numbers, and the public tensors. -/
structure Set [Reach] (Z : Frame) (B : Batch) (S : Starts) (W L : World) (i : ℕ) (w : Layer) : Prop extends Tiled B S W L where
  sizes : Z.ok B
  long : Beside (longData Z B) W L
  weights : ∀ q ∈ shapes Z i, ∀ e, Ok e → (weights i q.1 q.2).val L e = w q.1 (vals e q.2)
theorem Set.toBasis [Reach] (C : Set Z B S W L i w) : Basis Z B W L i w := ⟨C.sizes, C.long, fun q m => C.weights q (List.mem_of_mem_filter m)⟩
theorem normed_forced (b : Beside (longData Z B) W L) (ok : 0 < Z.width) {key numbers gain} (h : (normRules Z B i key numbers x).Hold L) {X N G} (hx : ∀ e, Here B a s t e → x.val L e = X (e Z.d))
    (hN : ∀ e, Ok e → (weights i numbers (each [number, piece])).val L e = N (vals e (each [number, piece]))) (hG : ∀ e, Ok e → (weights i gain (each [Z.d])).val L e = G (vals e (each [Z.d]))) (e) (H : Here B a s t e) :
    (normedEx Z B i key gain x).val L e = normed Z N G X (e Z.d) := by
  reals [normedEx, normWords, hx e H, hG e H.ok, H.tok, normed, vals_each, ← norm_forced b ok h H hx (by simpa using hN)]; ring
theorem val_times (C : Basis Z B W L i w) (H : Here B a s t e) {N} (hx : ∀ e, Here B a s t e → x.val L e = N (e Z.d)) (key lines) (m : (key, lines ++ each [Z.d]) ∈ (shapes Z i).filter (·.1 ≠ "sources") := by simp [shapes, each])
    (free : ∀ k, vals (update e Z.d k) lines = vals e lines := by simp [channel]) : (times Z i x key lines).val L e = line Z.width N (w key) (vals e lines) :=
  total_here H Z.d (Nat.sub_add_cancel C.sizes.1) fun k _ H => by rw [val_mul, hx _ H, C.weights _ m _ H.ok]; simp [free]
variable [Reach] (C : Set Z B S W L i w)
include C
theorem val_turning (H : Here B a s t e) {τ} (st : t - B.start S a s t = τ) {turn} {y : Dy} (m : (turn, each [Z.turn, pair, trig, half]) ∈ shapes Z i) {A : ℕ → ℚ} (hA : ∀ k < 2, y.val L (update e other k) = A (2 * e pair + k)) :
    (sum other (⟨byPosition B B.own fun u => Ex.sums [trig, half] (.leaf ⟨.long, i, turn⟩ (.on [u, pos] :: each [pair, trig, half]) * datum "rotation" [trig, side, other]), 133⟩ * y)).val L e = turned (w turn) τ A (2 * e pair + e side) := by
  have sp := H.start C.ok C.laid.admits rfl; have := Reach.is; have := C.sizes.2.2.2.2.2.2.2.2.2; have p := H.ok pair
  have tw (k) (hk : k < 2) (j) (hj : j < 2) : w turn [τ, e pair, k, j] = L ⟨.long, i, turn⟩ [τ, e pair, k, j] / 2 ^ 133 := by
    simpa [weights] using (C.weights _ m _ (((H.ok.update (v := Z.turn) (i := τ) (by simp; omega)).update (v := trig) (i := k) (by simp; omega)).update (v := half) (i := j) (by simp; omega))).symm
  have rot (k) (hk : k < 2) (p) (hp : p < 2) (j) (hj : j < 2) : L ⟨.data, 0, "rotation"⟩ [k, p, j] = [1, 0, 0, 1, 0, -1, 1, 0].getD (4 * k + 2 * p + j) 0 :=
    (congrFun (C.same _ (by simp)) _).trans (C.data.data _ (List.mem_append_right _ (.head _)) _ (by simp; omega))
  have pos {e} (H : Here B a s t e) (f : Var → Ex) (g : ℕ → ℤ) (h : ∀ v, v = B.span ∨ v = B.own → ∀ k, (f v).val L (update e v k) = g (32 * k + e pos)) : (byPosition B B.own f).val L e = g τ := by
    have : (byPosition B B.own f).val L e = (byPosition B B.own fun v => .upTo (32 * 256) fun r => .tie (radix [v, pos]) (num r) * .num (g r)).val W e := by
      have sp' := H.span C.ok
      unfold byPosition; split_ifs
      · exact sum_congr rfl fun k m => by rw [Ex.val_mul, Ex.val_mul, C.val _ _ (by simp [Batch.reads]), h _ (.inr rfl)]; simp at m; simp [mul_comm, show k * 32 + e pos < 8192 by omega]
      · rw [← update_eq_self B.span e, h _ (.inl rfl)]; simp [mul_comm]; omega
    rw [this, val_byPosition C.ok C.laid H.ok (.inl rfl) (g := fun r => if r < 8192 then g r else 0) fun v h k => by rcases h with rfl | rfl <;> simp [mul_comm], H.card, H.slot, H.row, st, if_pos (by omega)]
  refine (total_here H other rfl (f := fun j => (∑ k ∈ range 2, ∑ h ∈ range 2, L ⟨.long, i, turn⟩ [τ, e pair, k, h] * L ⟨.data, 0, "rotation"⟩ [k, e side, j] : ℤ) / 2 ^ 133 * A (2 * e pair + j)) fun j hj H => ?_).trans ?_
  · rw [val_mul, Dy.val, pos H _ (fun r => ∑ k ∈ range 2, ∑ h ∈ range 2, L ⟨.long, i, turn⟩ [r, e pair, k, h] * L ⟨.data, 0, "rotation"⟩ [k, e side, j]) fun v h k => by rcases h with rfl | rfl <;> simp [datum], ← hA j hj]
  · rcases show e side = 0 ∨ e side = 1 by have := H.ok side; simp at this; omega with q | q <;> simp [sum_range_succ, turned, q, rot, tw, show (2 * e pair + 1) / 2 = e pair by omega] <;> ring
theorem val_turned (H : Here B a s t e) {τ} (st : t - B.start S a s t = τ) {turn sums} {v : Var} (m : (turn, each [Z.turn, pair, trig, half]) ∈ shapes Z i) (hv : v.name = 7 ∨ v.name = 13) {A : ℕ → ℚ}
    (hA : ∀ k < 2, (plainSums B i sums v).val L (update e side k) = A (2 * e pair + k)) : (turnedSum B i turn sums v).val L e = turned (w turn) τ A (2 * e pair + e side) :=
  val_turning C H st m fun j hj => by rw [← hA j hj]; rcases hv with h | h <;> simp [plainSums, channel, h]
variable (h : ∀ R ∈ attentionRules Z B i x ++ (attentionPlates Z B i x).map (·.loose), R.Hold L) {X : ℕ → ℕ → ℚ}
include h
theorem projected {τ} (st : t - B.start S a s t = τ) (hx : ∀ e, Here B a s t e → x.val L e = X τ (e Z.d)) (H : Here B a s t e) : let c := 2 * e pair + e side
    (queries Z B i).value.val L e = query Z w X τ (e Z.head) c ∧ (keys Z B i).value.val L e = key Z w X τ (e Z.source) c ∧ (values Z B i).value.val L e = value Z w X τ (e Z.source) c := by
  simp only [attentionRules, attentionPlates, List.map_cons, List.cons_append, List.nil_append, List.forall_mem_cons] at h
  obtain ⟨n, -, -, z, q, k, -⟩ := h
  have n : ∀ e, _ → (first Z B i x).val L e = input Z w X τ _ := normed_forced C.long C.sizes.1 n hx (C.weights ("numbers1", _) (by simp [shapes, each])) (C.weights ("gain1", _) (by simp [shapes, each]))
  have z (j) (hj : j < 2) := by
    have H := H.update side (i := j) (by simp; omega); have z := zeros (z _ H.ok)
    simp only [List.forall_mem_cons, val_sub, sub_eq_zero, val_times C.toBasis H n "q" (channel Z.head), val_times C.toBasis H n "k" (channel Z.source)] at z
    exact And.intro z.1 z.2.1
  exact ⟨(stored ((q e H.ok).of_all (.head _))).trans (congrArg _ (val_turned C H st (by simp [shapes, each]) (by simp) fun j m => (z j m).1.trans (by simp [channel]))),
    (stored ((k e H.ok).of_all (.head _)) (.head _) ⟨rfl, show 0 + turnedEntry.width ≤ 180 by decide⟩).trans (congrArg _ (val_turned C H st (by simp [shapes, each]) (by simp) fun j m => (z j m).2.trans (by simp [channel]))),
    (stored ((k e H.ok).of_all (.tail _ (.head _))) (.tail _ (.head _))).trans (by rw [val_times C.toBasis H n "v" _]; simp [value, channel])⟩
theorem middle_forced {o τ} (st : B.start S a s (o + τ) = o) (hx : ∀ r ≤ τ, ∀ e, Here B a s (o + r) e → x.val L e = X r (e Z.d)) (e) (H : Here B a s (o + τ) e) : (middles Z B i).value.val L e = middle Z w X τ (e Z.d) := by
  have pr (r) (m : r ≤ τ) {e} := projected C h (e := e) (by rw [start_between (t := o + τ) (by omega) (by omega), st, Nat.add_sub_cancel_left]) (hx r m)
  simp only [attentionRules, attentionPlates, List.map_cons, List.cons_append, List.nil_append, List.forall_mem_cons] at h
  obtain ⟨-, qw, mx, z, -, -, sc, md, -⟩ := h
  obtain ⟨-, -, h0, -, s0, -⟩ := C.sizes
  have two {e} (H : Here B a s (o + τ) e) {y : Dy} {f : ℕ → ℚ} (h : ∀ p < 64, ∀ j < 2, Here B a s (o + τ) (update (update e pair p) side j) → y.val L (update (update e pair p) side j) = f (2 * p + j)) :
    (Dy.sums [pair, side] y).val L e = ∑ c ∈ range 128, f c := (total_here H pair rfl fun p m H => total_here H side rfl (h p m)).trans (sum_range_mul f 64 2).symm
  have far {e} (H : Here B a s (o + τ) e) {r} (m : r ≤ τ) (p : 32 * e (keyspan B) + e Axis.key = o + r) : let c := 2 * e pair + e side
      (atKeys Z B i (keys Z B i)).val L e = source Z w (e Z.head) (key Z w X r · c) ∧ (atKeys Z B i (values Z B i)).val L e = source Z w (e Z.head) (value Z w X r · c) := by
    obtain ⟨u, U⟩ := H.move (r := o + r) (by have := H.span C.ok; omega)
    have k (g) (m' : g < Z.sources) := (pr r m (((U.update Z.source (i := g) (by simp; omega)).update pair (H.ok pair)).update side (H.ok side))).2
    constructor <;> refine total_here H _ (Nat.sub_add_cancel s0) fun g m' G => ?_ <;>
      rw [val_mul, sub_eq_zero.1 ((val_sub ..).symm.trans (zeros (z _ G.ok) _ (.tail _ (.tail _ (.head _))))), C.weights ("sources", _) (by simp [shapes, each]) _ G.ok] <;>
      have := k g m' <;> simp [Site.value, Site.part, Dy.val_leaf, keys, values, site, channel, U.card, U.slot, U.row] at this <;> simp [Site.read, Dy.val_leaf, keys, values, site, channel, H.card, H.slot, p, this]
  have mix {e} (H : Here B a s (o + τ) e) : (mixes Z B i).value.val L e = mixed Z w X τ (e Z.head) (2 * e pair + e side) := by
    have sp := H.span C.ok; have sp' := H.start C.ok C.laid.admits st
    have r := Words.range qw H.ok (by simp [queryWords]) (by simp [queryWords]) C.long words_in.2.1
    have f (k j) : vals (atKey B e k j) (tok B [Z.head]) = [a, s, o + τ, e Z.head] ∧ vals (update (atKey B e k j) (keyspan B) k) (tok B [Z.head]) = [a, s, o + τ, e Z.head] := by simp [atKey, H.card, H.slot, H.row]
    generalize hR : ((L ⟨.long, i, "query" ++ "/" ++ "reference"⟩ [a, s, o + τ, e Z.head] - 2 ^ 260 : ℤ) : ℚ) * 8 = R
    have entry (k) (hk : Near (e B.span) k) (j) (hj : j < 32) : let P := o ≤ 32 * k + j ∧ 32 * k + j ≤ o + τ; let g := R - score Z w X τ (e Z.head) (32 * k + j - o)
        (scores Z B i).value.val L (update (atKey B e k j) (keyspan B) k) = (if P then decay g else 0) ∧ ((scores Z B i).part "highest").val L (atKey B e k j) = (if P then if g < 8 then 1 else 0 else 0) ∧ (P → 0 ≤ g) := by
      intro P g
      have K := H.atKey C.ok hk hj; have tl := tile_le C.ok sp.1 hk.2 hk.1; have : k ≤ e B.span := hk.2
      have lt : (later B).val L (atKey B e k j) = if P then 0 else 1 := by
        rw [C.val _ _ later_names, val_hidden C.ok C.laid K.ok C.tiles, K.card, K.slot]; simp [atKey, tl.1, tl.2.1, P]
        rw [Batch.start, show (o + τ) / 32 = e B.span by omega] at st; split_ifs <;> omega
      have ok : (scores Z B i).entry.ok := (entries_ok scoreEntry (by simp [entries])).1
      obtain ⟨l, -, v, y⟩ := Site.loose (s := scores Z B i) ok le_rfl ((sc _ K.ok).of_all (.head _))
      have m := ((sc _ K.ok).of_all (.tail _ (.head _))).exact.zero _ (.head _)
      rw [val_sub, (y rfl).2, val_whole, lt, sub_eq_zero, Int.cast_inj] at m
      have d := l.decay rfl ok
      rw [show Dy.val L (update _ _ k) _ = (scores Z B i).value.val L (atKey B e k j) by simp [Site.value, Site.part, Dy.val_leaf, scores, site, tiled], v (.head _), (y rfl).1]
      by_cases q : P <;> simp only [m, q, if_true, if_false, zero_ne_one, one_ne_zero, false_and, false_or, or_false, true_and] at d lt ⊢; swap; · simp [d]
      have K' := K.update (keyspan B) (i := k) (by have := hk.2; simp; omega)
      rw [show (scoreSum Z B i).val L _ = g by
        rw [scoreSum, val_sub, val_mul, val_mul, val_mul, (at_tile C.toTiled H hk hj).2, show Dy.val L _ (Dy.sums _ _) = (Dy.sums [B.span, keyspan B] (triangle B *
          Dy.sums [pair, side] ((queries Z B i).value * atKeys Z B i (keys Z B i)))).val L (atKey B e k j) by simp [triangle, datum, mul_sum, mul_assoc], (at_tile C.toTiled H hk hj).1,
          two K' (f := fun c => query Z w X τ (e Z.head) c * source Z w (e Z.head) (key Z w X (32 * k + j - o) · c)) fun _ _ _ _ G => by
            rw [val_mul, (pr τ le_rfl G).1, (far G (r := 32 * k + j - o) (by omega) (by simp [atKey]; omega)).1]; simp [atKey]]
        reals [queryWords, f, lt, g, score, ← hR]; push_cast; ring] at d
      exact ⟨d.2.1, by rw [d.2.2]; split <;> simp, fun _ => d.1⟩
    have y := zeros (z e H.ok)
    have sh (y : Dy) : (Dy.sums [tile B, keyspan B, Axis.key] (shares Z B i * y)).val L e = (Dy.sums [tile B, keyspan B, Axis.key] (triangle B * ((scores Z B i).value * ((queryWords Z B i).field "factor" * (.two (-38) * y))))).val L e := by
      simp only [shares, sums_cons, sums_nil, val_sum, val_mul, mul_assoc]
    generalize hF : L ⟨.long, i, "query" ++ "/" ++ "factor"⟩ [a, s, o + τ, e Z.head] = F
    have s1 : (Dy.sums [tile B, keyspan B, Axis.key] (shares Z B i)).val L e = _ := (Eq.trans (by simp) (sh 1)).trans (seen C.toTiled H rfl sp'.1 (f := fun r => F / 2 ^ 38 * decay (R - score Z w X τ (e Z.head) r)) fun k m j m' => by
      reals [(entry k m j m').1, queryWords, f, hF]; split <;> ring)
    have s2 := (sh (atKeys Z B i (values Z B i))).trans (seen C.toTiled H rfl sp'.1 (f := fun r => F / 2 ^ 38 * (decay (R - score Z w X τ (e Z.head) r) * source Z w (e Z.head) (value Z w X r · (2 * e pair + e side)))) fun k m j m' => by
      reals [(entry k m j m').1, queryWords, f, hF]; split; swap; · simp
      rw [(far ((H.atKey C.ok m m').update (keyspan B) (i := k) (by have := m.2; simp; omega)) (r := 32 * k + j - o) (by omega) (by simp [atKey]; omega)).2]; simp [atKey]; ring)
    have s3 := in_row C.toTiled H rfl sp'.1 (f := fun r => if R - score Z w X τ (e Z.head) r < 8 then 1 else 0) fun k m j m' => (entry k m j m').2.1
    reals [s1, s3, queryWords, H.tok, hF, ← mul_sum] at y r
    obtain ⟨-, -, -, y1, y2, y3, -⟩ := y; obtain ⟨r1, r2, r3, -, r4, -⟩ := r
    have ref : reference Z w X τ (e Z.head) = R := by
      obtain ⟨j, m, q⟩ := exists_ne_zero_of_sum_ne_zero (s := range (τ + 1)) (f := fun r => if R - score Z w X τ (e Z.head) r < 8 then (1 : ℚ) else 0) (by have := Int.cast_nonneg (R := ℚ) r4.1; linarith)
      have a := le_sup' (score Z w X τ (e Z.head)) m
      have b : (range (τ + 1)).sup' nonempty_range_add_one (score Z w X τ (e Z.head)) ≤ R := sup'_le _ _ fun r m => by
        have := mem_range.1 m; have := (entry ((o + r) / 32) (by rw [Near, Fold.most_off]; omega) ((o + r) % 32) (by omega)).2.2 (by omega)
        rwa [Nat.div_add_mod, Nat.add_sub_cancel_left, sub_nonneg] at this
      have := of_not_not fun c => q (if_neg c)
      generalize (_ - 2 ^ 260 : ℤ) = N at hR
      rw [reference, ← hR, mul_comm]; exact congrArg (fun x : ℤ => (x : ℚ) * 8) (Int.ceil_eq_iff.2 ⟨by linarith only [a, this, hR], by linarith only [b, hR]⟩)
    rw [stored (mx e H.ok) (List.mem_of_getElem? (i := 3) rfl), s2, ← mul_sum]
    simp only [mixed, mean, weight, ref]
    generalize ∑ r ∈ range (τ + 1), decay _ = T, L ⟨_, _, _ ++ "under"⟩ _ = U, L ⟨_, _, _ ++ "over"⟩ _ = V at y2 y3 r2 r3 ⊢
    have u := Int.cast_nonneg (R := ℚ) r2.1; have v := Int.cast_nonneg (R := ℚ) r3.1; have u' := (Int.cast_lt (R := ℚ)).2 r2.2
    push_cast at u'
    have F0 : (F : ℚ) ≠ 0 := fun q => by rw [q] at y3; linarith
    have T' := mul_left_cancel₀ F0 (show F * (T * 2 ^ 155) = F * (U + V + 1) by linarith)
    have T0 : 0 < T := by linarith
    rw [Int.floor_eq_iff.2 ⟨(le_div_iff₀ T0).2 (show F * T ≤ _ by linarith), (div_lt_iff₀ T0).2 (by linarith)⟩]
  rw [stored ((md e H.ok).of_all (.head _)) (List.mem_of_getElem? (i := 4) rfl), val_add, hx τ le_rfl e H, middle]
  exact congrArg (nearest <| _ + ·) (total_here H _ (Nat.sub_add_cancel h0) fun g _ H => two H fun _ _ _ _ H => by rw [val_mul, mix H, C.weights ("o", _) (by simp [shapes, each]) _ H.ok]; simp [channel])
end KL.Bf16
