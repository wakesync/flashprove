-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenFill.lean: the honest values of a layer's tables and tensors, and that stream and attention meet their rules (after LlamaFill). -/
import KL.TenValid
import KL.LlamaFill
namespace KL.Ten
open Finset Function Spec
open Ints hiding Norm Input sixteenths Heads keys keys_fill
open Nemotron (tok row each Axis.tile Axis.key Axis.keyspan update_other val_two)
open Llama (Tables Stores pA cA Packed sum_tile)

def Coding.flat [Dims] (K : Coding) (n : ℕ → ℤ) (k : ℕ) : ℤ := K.feature n (k / K.columns) (k % K.columns)
section
variable (S : Settings) (M : Block) (N : Norm) (B : Batch) (w : Layer) (V : ℕ → ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℕ → ℕ → ℕ → Row) (L : Starts)
def streamTables : Tables := let b := S.code.bits + 3
  [("outer/length", fun | [a, s, t] => N.rootFields (V a s t) | _ => []), ("outer/scale", fun | [a, s, t] => N.scaleFields b (V a s t) | _ => []),
  ("stream/rest", fun | [a, s, t, c] => N.restFields b (V a s t) c | _ => []), ("stream", fun | [a, s, t, c] => [(b - N.less, N.raw b (V a s t) c)] | _ => [])]
def streamStores : Stores := let b := S.code.bits + 3
  [("carry", fun | [a, s, t] => (N.row b (V a s t)).carry | _ => 0), ("stream/x", fun | [a, s, t, c] => halfSteps b N.less (N.code b (V a s t) c) | _ => 0),
  ("stream/features", fun | [a, s, t, k] => S.code.flat (N.code b (V a s t) · / 8) k | _ => 0)]
/-! X a s o is the stream of the request that starts at the row o. -/
def scoreAt (a s t r g h : ℕ) : ℤ := cross S M w (X a s (B.start L a s t)) (t - B.start L a s t) (X a s (B.start L a s r)) (r - B.start L a s r) g h
def gapAt [Reach] (a s u p g h j : ℕ) : ℤ := let t := 32 * tileRow u + p; let r := 32 * tileColumn u + j
  M.soft.gap (score S M w (X a s (B.start L a s t)) (t - B.start L a s t) g h) t (B.start L a s t) r (scoreAt S M B w X L a s t r g h)
def headTables [Reach] : Tables := [
  ("queries", fun | [a, s, t, g, h, p, c] => [(M.q.shift, (M.q.scale.getD (64 * (Dims.heads * g + h) + c) 0 * rotated S M (t - B.start L a s t) (fun p => sums S w (X a s (B.start L a s t)) "q" (t - B.start L a s t) [g, h, p, c]) p c + 2 ^ (M.q.shift - 1)) % 2 ^ M.q.shift)] | _ => []),
  ("keys", fun | [a, s, t, h, p, c] => M.v.fields M.k.shift (M.k.scale.getD (64 * h + c) 0 * rotated S M (t - B.start L a s t) (fun p => opened S w (X a s (B.start L a s t)) "k" (t - B.start L a s t) [h, p, c]) p c) (valueSum S M w (X a s (B.start L a s t)) (t - B.start L a s t) [h, p, c]) | _ => []),
  ("scores", fun | [a, s, u, p, g, h, j] => M.soft.fields (gapAt S M B w X L a s u p g h j) | _ => []),
  ("heads", fun | [a, s, t, g, h] => M.soft.headFields (M.scale.getD (Dims.heads * g + h) 0) (score S M w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (t - B.start L a s t) B | _ => []),
  ("o/rest", fun | [a, s, t, g, h, p, c] => [(M.soft.shift, (M.soft.averaged (M.scale.getD (Dims.heads * g + h) 0) (score S M w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value S M w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) + 2 ^ (M.soft.shift - 1)) % 2 ^ M.soft.shift)] | _ => []),
  ("o", fun | [a, s, t, g, h, p, c] => M.soft.signedFields (M.soft.attend (M.scale.getD (Dims.heads * g + h) 0) (score S M w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value S M w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t)) | _ => [])]
def headStores [Reach] : Stores := [("q/sum", fun | [a, s, t, g, h, p, c] => sums S w (X a s (B.start L a s t)) "q" (t - B.start L a s t) [g, h, p, c] | _ => 0), ("k/sum", fun | [a, s, t, h, p, c] => opened S w (X a s (B.start L a s t)) "k" (t - B.start L a s t) [h, p, c] | _ => 0),
  ("q", fun | [a, s, t, g, h, p, c] => query S M w (X a s (B.start L a s t)) (t - B.start L a s t) g h p c | _ => 0), ("k", fun | [a, s, t, h, p, c] => key S M w (X a s (B.start L a s t)) (t - B.start L a s t) h p c | _ => 0), ("v", fun | [a, s, t, h, p, c] => value S M w (X a s (B.start L a s t)) (t - B.start L a s t) h p c | _ => 0),
  ("coarse", fun | [a, s, u, p, g, h, j] => M.soft.step (gapAt S M B w X L a s u p g h j) | _ => 0), ("fine", fun | [a, s, u, p, g, h, j] => M.soft.factor (gapAt S M B w X L a s u p g h j) | _ => 0),
  ("at_top", fun | [a, s, u, p, g, h, j] => if gapAt S M B w X L a s u p g h j = 0 then 1 else 0 | _ => 0), ("P", fun | [a, s, u, p, g, h, j] => M.soft.weight (gapAt S M B w X L a s u p g h j) | _ => 0),
  ("mix", fun | [a, s, t, g, h, p, c] => M.soft.mix (score S M w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value S M w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) | _ => 0),
  ("o/value", fun | [a, s, t, g, h, p, c] => M.soft.attend (M.scale.getD (Dims.heads * g + h) 0) (score S M w (X a s (B.start L a s t)) (t - B.start L a s t) g h) (value S M w (X a s (B.start L a s t)) · h p c) (t - B.start L a s t) - 128 | _ => 0)]
end
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {Z : Sizes} {w : Layer} {V : ℕ → ℕ → ℕ → ℕ → ℤ} {n : ℕ} {S : Settings} {M : Block} {N : Norm} {K : Coding}
def Featured [Dims] (W : World) (i : ℕ) (key : String) (a s t : ℕ) (K : Coding) (n : ℕ → ℤ) : Prop := ∀ j < K.features, ∀ c < K.columns, W ⟨.cell, i, key⟩ [a, s, t, K.columns * j + c] = K.feature n j c
theorem featured_of [Dims] {key n} (h : ∀ k, Keeps W i key [a, s, t, k] (K.flat n k)) : Featured W i key a s t K n := fun j hj c hc => by
  have := h (K.columns * j + c)
  rw [Coding.flat, Nat.mul_add_div K.sizes.2.2.1, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc] at this
  exact this ((Coding.abs_feature n hj c).trans (by norm_num))
theorem features_fill [Dims] (H : Here B a s t e) {key table first n} (h : Featured W i key a s t K n) (hb : ∀ c < Dims.width, ∀ k < K.bits, planes W ⟨.cell, i, table⟩ [a, s, t, c] (first + k) = bit (n c) k) :
    prime ∣ (features B i K key table first).val W e := by
  have z := K.axes; have hj : e K.axis < K.features := z.1 ▸ Nat.lt_succ_of_le (H.ok _); have hc : e K.column < K.columns := z.2.1 ▸ Nat.lt_succ_of_le (H.ok _)
  rw [features, Ex.val_sub, H.sum K.part z.2.2.1 (f := fun k => Code.feature (K.parts.getD k []) (n (K.columns * k + e K.column)) (e K.axis)) fun k hk H => by
    have q := (K.coefs _ hj).1 k hk
    values [Code.rule, Cell.val_form, H.token, val_two, z.2.1, update_other (u := K.axis) (v := K.part) (by simp),
      update_other (u := K.column) (v := K.part) (by simp), ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, hk, q.1, if_true, Code.feature]
    rw [weigh_congr (b' := bit (n (K.columns * k + e K.column))) (first' := 0) _ fun l m => by rw [hb _ (by nlinarith) l (by omega), zero_add]]]
  values [featured, H.token, val_two, z.2.1]
  exact dvd_eq (h _ hj _ hc)
theorem Norm.abs_x [Dims] {b V} (ok : N.ok b) (c) : |halfSteps b N.less (N.code b V c)| ≤ 2 ^ 126 :=
  have := of_decide_eq_true ok; (abs_halfSteps (by omega) (by omega) (raw_range ok c)).trans (by norm_num)
/-- The world holds these rows of the stream. -/
def Holds (S : Settings) (W : World) (i n : ℕ) (X : ℕ → ℕ → ℕ → Row) (less : ℕ) : Prop := ∀ a s, ∀ t < n, W ⟨.cell, i, "carry"⟩ [a, s, t] = (X a s t).carry ∧
  (∀ c, W ⟨.cell, i, "stream/x"⟩ [a, s, t, c] = halfSteps (S.code.bits + 3) less ((X a s t).code c)) ∧ Featured W i "stream/features" a s t S.code ((X a s t).code · / 8)
theorem stream_fill {A key} (D : Llama.Made W i (streamTables S N V) (streamStores S N V)) (ok : N.ok (S.code.bits + 3)) (h : N.closes (S.code.bits + 3) A)
    (hV : ∀ a s, ∀ t < n, ∑ c ∈ range Dims.width, V a s t c ^ 2 ≤ A ^ 2) : Holds S W i n (fun a s t => N.row (S.code.bits + 3) (V a s t)) N.less ∧ ∀ {a s t e}, Here B a s t e → t < n →
      ((∀ c < Dims.width, W ⟨.cell, i, key⟩ [a, s, t, c] = V a s t c) → (N.outer B i (S.code.bits + 3) key).At W e) ∧ prime ∣ (features B i S.code "stream/features" "stream" (3 - N.less)).val W e := by
  simp only [Llama.Made, streamTables, streamStores, List.forall_mem_cons] at D
  obtain ⟨⟨T1, T2, T3, T4, -⟩, U1, U2, U3, -⟩ := D
  have st : Holds S W i n (fun a s t => N.row (S.code.bits + 3) (V a s t)) N.less := fun a s t ht => ⟨U1 _ ((N.closes_of ok h (hV a s t ht)).2.2.2.2.trans (two_pow_le (by omega))), fun c => U2 _ (N.abs_x ok c), featured_of fun _ => U3 _⟩
  refine ⟨st, fun {a s t e} H ht => ?_⟩
  have f := N.closes_of ok h (hV a s t ht)
  exact ⟨fun v => Norm.outer_fill ok f.1 H v (T1 _) (T2 _) f.2.1 (T3 _) (T4 _) ((st a s t ht).2.1 _) (st a s t ht).1, features_fill H (st a s t ht).2.2 fun c _ k hk =>
    (less_bits (f := 0) (l := N.less) ((T4 [a, s, t, c]).1 _) (by have := of_decide_eq_true ok; omega) hk le_rfl).trans (by rw [show spell _ 0 (S.code.bits + 3 - N.less) = _ from (T4 [a, s, t, c]).2.1 (N.raw_range ok c).1 (N.raw_range ok c).2]; rfl)⟩
theorem heads_fill [Reach] (hB : B.tiled) (hW : Based (tileData B) W) {L} (hL : Lays B L W) {X : ℕ → ℕ → ℕ → ℕ → Row} (K : Sound S M N Z w) (T : Told S M B W i) (hw : W.weights i = w) (D : Llama.Made W i (headTables S M B w X L) (headStores S M B w X L)) (G : ∀ a s o, ∀ t < 32 * Reach.spans, Good S N (X a s o t))
    (st : Holds S W (i - 1) (32 * B.spans) (fun a s t => X a s (B.start L a s t) (t - B.start L a s t)) M.before) (H : Here B a s t e) {o τ} (so : B.start L a s t = o) (hτ : t - o = τ) : (project S M B i).At W e ∧ (M.soft.attention B i [gA, hA] [pA, cA] [hA, pA, cA] (scoreOf M B i) (given i "o" (each [gA, hA]))).At W e ∧
      (W ⟨.cell, i, "middle"⟩ [a, s, t, e channel] = middle S M w (X a s o) τ (e channel) → prime ∣ (output M B i).val W e) ∧
      |W ⟨.cell, i, "q"⟩ (vals e (tok B [gA, hA, pA, cA]))| ≤ 2 ^ 15 ∧ |W ⟨.cell, i, "k"⟩ (vals e (tok B [hA, pA, cA]))| ≤ 2 ^ 15 := by
  simp only [Llama.Made, headTables, headStores, List.forall_mem_cons] at D
  obtain ⟨⟨T1, T2, T3, T4, T5, T6, -⟩, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, -⟩ := D
  have ok := (of_decide_eq_true K.ok).1; have f := of_decide_eq_true K.fits; have mo : S.most ≤ 2 ^ 126 := by have := (of_decide_eq_true K.all).1; unfold Settings.most; omega
  have sp := H.span hB; have sp' := H.start hB hL.admits so; have ht : τ < 32 * Reach.spans := by omega
  have lt {a s r} (m : r < 32 * B.spans) : r - B.start L a s r < 32 * Reach.spans := by have := hL.admits.reach (a := a) (s := s) hB m; have := hB.sizes; omega
  have P : Packed B L W a s t τ := ⟨hB, hL, so ▸ hτ⟩
  have ot : o ≤ t := so ▸ start_le
  replace st := st a s t (by omega)
  simp only [so, hτ] at st
  have hg : e gA < Dims.queries := gA_lt H.ok; have hh : e hA < Dims.heads := hA_lt H.ok; have hp : e pA < 2 := Nat.lt_succ_of_le (H.ok _); have hc : e cA < 64 := Nat.lt_succ_of_le (H.ok _)
  have sm (key) {us} (ho) : (sumsOf S B i key us).val W e = sums S w (X a s o) key τ (us.map e) := hw ▸ val_line H ho st.2.2
  have op (key) : (openedOf S B i key).val W e = opened S w (X a s o) key τ [e hA, e pA, e cA] := by
    values [openedOf, (P.vals H).1, (P.vals H).2.1, sm key (us := [hA, pA, cA]) (by simp), opened, hw]
    split_ifs <;> simp
  have su (p) (hp : p < 2) : W ⟨.cell, i, "q/sum"⟩ [a, s, t, e gA, e hA, p, e cA] = sums S w (X a s o) "q" τ [e gA, e hA, p, e cA] ∧ W ⟨.cell, i, "k/sum"⟩ [a, s, t, e hA, p, e cA] = opened S w (X a s o) "k" τ [e hA, p, e cA] :=
    have b := K.sums (G a s o τ ht) hg hh hp hc; by subst hτ so; exact ⟨U1 _ (b.1.trans mo), U2 _ (b.2.1.trans mo)⟩
  have qk (r) (hr : r < 32 * B.spans) (p) (hp : p < 2) (c) (hc : c < 64) : W ⟨.cell, i, "q"⟩ [a, s, r, e gA, e hA, p, c] = query S M w (X a s (B.start L a s r)) (r - B.start L a s r) (e gA) (e hA) p c ∧ W ⟨.cell, i, "k"⟩ [a, s, r, e hA, p, c] = key S M w (X a s (B.start L a s r)) (r - B.start L a s r) (e hA) p c :=
    have b := (K.heads (G a s _ _ (lt hr)) (lt hr) hg hh).1 p hp c hc; ⟨U3 _ (b.1.trans (by norm_num)), U4 _ (b.2.trans (by norm_num))⟩
  have v (r) : W ⟨.cell, i, "v"⟩ [a, s, r, e hA, e pA, e cA] = value S M w (X a s (B.start L a s r)) (r - B.start L a s r) (e hA) (e pA) (e cA) := U5 _ ((Value.abs_of ok.2.2.2.1 _).2.trans (by norm_num))
  have ov (g) (hg : g < Dims.queries) (h) (hh : h < Dims.heads) (p c) : W ⟨.cell, i, "o/value"⟩ [a, s, t, g, h, p, c] = M.soft.attend (M.scale.getD (Dims.heads * g + h) 0) (score S M w (X a s o) τ g h) (value S M w (X a s o) · h p c) τ - 128 := by
    subst hτ so; exact U11 _ (by have := abs_le.1 (K.attended (X := X a s (B.start L a s t)) (p := p) (c := c) ht hg hh).2; simp only [abs_le]; omega)
  have b := (K.heads (G a s o τ ht) ht hg hh).1 _ hp _ hc
  have qt := qk t (by omega) _ hp _ hc; have vt := v t
  rw [so, hτ] at qt vt
  have T1 := T1 [a, s, t, e gA, e hA, e pA, e cA]; have T2 := T2 [a, s, t, e hA, e pA, e cA]; have T5 := T5 [a, s, t, e gA, e hA, e pA, e cA]; have T6 := T6 [a, s, t, e gA, e hA, e pA, e cA]; have U10 := U10 [a, s, t, e gA, e hA, e pA, e cA]
  simp only [so, hτ] at T1 T2 T5 T6 U10
  have tn : (turned M B i "q" [gA, hA] (sumsOf S B i "q" [gA, hA, pA, cA])).val W e = M.q.scale.getD (64 * (Dims.heads * e gA + e hA) + e cA) 0 * rotated S M τ (fun p => sums S w (X a s o) "q" τ [e gA, e hA, p, e cA]) (e pA) (e cA) ∧
      (turned M B i "k" [hA] (openedOf S B i "k")).val W e = M.k.scale.getD (64 * e hA + e cA) 0 * rotated S M τ (fun p => opened S w (X a s o) "k" τ [e hA, p, e cA]) (e pA) (e cA) := by
    by_cases R : M.rotary
    · values [turned, R, if_true, String.reduceAppend, H.tok, val_given, val_angle P H, T.turn τ (by omega) _ hc, (T.scale _ hg _ hh).2 _ hc, rotated, su _ hp, su 0 (by omega), su 1 (by omega)]
      rcases show e pA = 0 ∨ e pA = 1 by omega with p | p <;> simp [p]
    · values [turned, R, Bool.false_eq_true, if_false, val_given, (T.scale _ hg _ hh).2 _ hc, rotated, op, sm "q" (us := [gA, hA, pA, cA]) (by simp)]
  have q := queries_fill (Q := [gA, hA, pA, cA]) (H.tok _) T1 tn.1 qt.1 (b.1.trans (by norm_num))
  have k := keys_fill ok.2.2.2.1 (K := [hA, pA, cA]) (H.tok _) T2 tn.2 (hw ▸ val_value P H (hw ▸ op "v") fun c _ => st.2.1 c) qt.2 (b.2.trans (by norm_num)) f.1.2.2.2.2.2.1 (K.sums (G a s o τ ht) hg hh hp hc).2.2
  refine ⟨.all (List.forall_mem_cons.2 ⟨q, List.forall_mem_cons.2 ⟨k.1, List.forall_mem_singleton.2 ⟨show Zero _ W e from ?_, nofun, nofun⟩⟩⟩), ?_, fun m => ?_,
    by rw [H.tok]; exact qt.1 ▸ b.1, by rw [H.tok]; exact qt.2 ▸ b.2⟩
  · have k2 := k.2
    simp only [List.map_cons, List.map_nil] at k2
    split_ifs <;> values [H.tok, op, sm "q" (us := [gA, hA, pA, cA]) (by simp), keyTable, keys, tab, su _ hp, vt, k2]
    exacts [⟨dvd_eq rfl, dvd_eq rfl, dvd_eq rfl⟩, dvd_eq rfl]
  · have tl (e : Env) : vals e (tiled B [gA, hA]) = [e B.card, e B.slot, e (Axis.tile B), e pos, e gA, e hA, e Axis.key] := by simp [tiled]
    refine Soft.attention_fill ok.2.2.2.2.1 f.1.2.2.2.2.2.2 hB hW hL (σs := fun l => M.scale.getD (Dims.heads * l.getD 0 0 + l.getD 1 0) 0) (by simp) (S := fun a s l t r => scoreAt S M B w X L a s t r (l.getD 0 0) (l.getD 1 0)) (Y := fun a s l t => score S M w (X a s (B.start L a s t)) (t - B.start L a s t) (l.getD 0 0) (l.getD 1 0))
      (U := (value S M w (X a s o) · (e hA) (e pA) (e cA))) (fun e he t m r m' => have : r / 32 ≤ t / 32 := m'.2; K.score (G _ _ _ _ (lt m)) (G _ _ _ _ (lt (by omega))) (lt m) (lt (by omega)) (gA_lt he) (hA_lt he))
      (fun e _ t _ => by intro o r m; have : o ≤ t := start_le; rw [scoreAt, start_between (t := t) (Nat.le_add_right ..) (by omega), Nat.add_sub_cancel_left]; rfl) (fun e _ => tl e ▸ ⟨T3 _, U6 _, U7 _, U8 _, U9 _⟩)
      (fun e _ => by rw [Nemotron.vals_tok]; exact T4 _) H (by omega) so ?_ (fun r m => ⟨by have := v (o + r); rwa [start_between (t := t) (by omega) (by omega), so, Nat.add_sub_cancel_left] at this, (Value.abs_of ok.2.2.2.1 _).1⟩)
      rfl (by values [val_given]; exact (T.scale _ hg _ hh).1) (by rw [so, hτ]; rfl) (f.2.1 _ hg _ hh).2.1 (H.tok _) T5 T6 U10 (ov _ hg _ hh ..)
    have t2 := tile_of hB (H.ok _); have hj : e Axis.key < 32 := Nat.lt_succ_of_le (H.ok _)
    have H1 : Here B a s (32 * tileRow (e (Axis.tile B)) + e pos) (update e B.span (tileRow (e (Axis.tile B)))) := ⟨H.ok.update (by simp; omega), by simp [H.card], by simp [H.slot], by simp [row]⟩
    have u := sum_tile hB hW H1 (k := tileColumn (e (Axis.tile B))) (by simpa [Ints.Near] using And.intro t2.2.2.2 t2.2.2.1) hj (x := (held i "q" (tok B [gA, hA, pA, cA]) * held i "k" (Nemotron.earlier B [hA, pA, cA])).sums [pA, cA])
    rw [atKey, tileAt_off, update_self, ← t2.2.1, update_eq_self_iff.2 (by simp), update_eq_self_iff.2 (by simp)] at u
    have H' := H1.update (Axis.keyspan B) (i := tileColumn (e (Axis.tile B))) (by simp; omega)
    rw [scoreOf, Ex.val_mul, Ex.val_num]
    refine congrArg _ ((Eq.trans (by simp [triangle, datum, mul_sum, mul_assoc]) u).trans (H'.sum pA rfl fun p hp H' => H'.sum cA rfl fun c hc H' => ?_))
    values [List.foldr_nil, H'.tok, Nemotron.vals_earlier, H'.card, H'.slot]
    simp [(qk (32 * tileRow (e (Axis.tile B)) + e pos) (by omega) p hp c hc).1, (qk (32 * tileColumn (e (Axis.tile B)) + e Axis.key) (by omega) p hp c hc).2]
  · have sm : (((held i "o/value" (tok B [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]).val W e = ∑ g ∈ range Dims.queries, ∑ h ∈ range Dims.heads, ∑ p ∈ range 2, ∑ k ∈ range 64,
        M.soft.attend (M.scale.getD (Dims.heads * g + h) 0) (score S M w (X a s o) τ g h) (value S M w (X a s o) · h p k) τ * w "o" [e channel, g, h, p, k] :=
      H.sum gA gA_size fun g hg H => H.sum hA hA_size fun k hk H => H.sum pA rfl fun p _ H => H.sum cA rfl fun d _ H => by
        values [List.foldr_nil, H.tok, hw]
        simp [ov g hg k hk]
    values [output, sm, H.tok, st.1, st.2.1, m]
    exact dvd_eq rfl
end KL.Ten
