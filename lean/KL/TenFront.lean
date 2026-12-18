-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenFront.lean: a layer's attention is forced, under any settings that pass. After KL/LlamaForced. -/
import KL.TenBounds
import KL.TenAttend
namespace KL.Ten
open Finset Function Spec Ints
open Nemotron (tok each earlier update_other val_two vals_earlier Axis.keyspan)
open Llama (pA cA member Packed sum_tile)
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {D : Data} {S : Settings} {L : Block} {X : ℕ → Row}

@[simp] theorem val_given (key ixs) : (given i key ixs).val W e = W ⟨.data, i, key⟩ (vals e ixs) := rfl
@[simp] theorem names_given (key ixs) : (given i key ixs).names = [⟨.data, i, key⟩] := rfl
/-- The public tensors of a layer. -/
structure Told (S : Settings) (L : Block) (B : Batch) (W : World) (i : ℕ) : Prop where
  turn : ∀ t < 32 * B.longest, ∀ c < 64, W ⟨.data, 0, "cos"⟩ [t, c] = S.cos.getD (64 * t + c) 0 ∧ W ⟨.data, 0, "sin"⟩ [t, c] = S.sin.getD (64 * t + c) 0
  scale : ∀ g < Dims.queries, ∀ h < Dims.heads, W ⟨.data, i, "o"⟩ [g, h] = L.scale.getD (Dims.heads * g + h) 0 ∧ ∀ c < 64,
    W ⟨.data, i, "q"⟩ [g, h, c] = L.q.scale.getD (64 * (Dims.heads * g + h) + c) 0 ∧ W ⟨.data, i, "k"⟩ [h, c] = L.k.scale.getD (64 * h + c) 0
  plain : Based (L.plain.data (S.bound L.plain) i "") W
  routed : ∀ R ∈ L.router, Based (R.half.data (S.bound R.half) i "routed_") W
theorem told (hW : Based ((body S).data B) W) (hi : i < S.layers.size) : Told S (S.block (i + 1)) B W (i + 1) := by
  have d (i) (hi : i ≤ S.layers.size) : Based (data S B i) W := hW.mono fun q m => .tail _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), m⟩))
  have p := (d 0 (by omega)).data; have d := d _ hi; have q := d.data
  simp only [data, if_true, i.succ_ne_zero, if_false, List.cons_append, List.forall_mem_cons, listed] at p q
  refine ⟨fun t _ c _ => ⟨(p.1 _ (by simp; omega)).trans ?_, (p.2.1 _ (by simp; omega)).trans ?_⟩, fun g _ h _ => ⟨(q.2.2.1 _ (by simp; omega)).trans ?_, fun c _ =>
    ⟨(q.1 _ (by simp; omega)).trans ?_, (q.2.1 _ (by simp; omega)).trans ?_⟩⟩, d.mono fun x m => by simp [data, m], fun R r => d.mono fun x m => by simp [data, Option.mem_def.1 r, m]⟩ <;>
    congr 1 <;> simp [KL.flat, volume, Nat.sub_add_cancel Dims.sizes.2.2.1.1] <;> ring
theorem val_angle [Reach] {L' p} (P : Packed B L' W a s p t) (H : Here B a s p e) (key) : (angle B key).val W e = W ⟨.data, 0, key⟩ [t, e cA] := by
  rw [← P.is, ← H.card, ← H.slot, ← H.row]
  exact val_byPosition P.ok P.laid H.ok (.inl rfl) (g := fun t => W ⟨.data, 0, key⟩ [t, e cA]) fun v h k => by rcases h with rfl | rfl <;> simp
theorem val_value [Reach] {L' r} (P : Packed B L' W a s r t) (H : Here B a s r e) (op : (openedOf S B i "v").val W e = opened S (W.weights i) X "v" t [e hA, e pA, e cA])
    (hx : ∀ c < Dims.width, W ⟨.cell, i - 1, "stream/x"⟩ [a, s, r, c] = halfSteps (S.code.bits + 3) L.before ((X t).code c)) : (valueOf S L B i).val W e = valueSum S L (W.weights i) X t [e hA, e pA, e cA] := by
  have sm : _ = dot _ fun k => W.weights i "v" ([e hA, e pA, e cA] ++ k) := H.sum (W := W) channel (x := held (i - 1) "stream/x" (tok B [channel]) * weight i "v" (each [hA, pA, cA, channel])) channel_size
    fun c m H => show _ = halfSteps (S.code.bits + 3) L.before ((X t).code c) * _ by values [H.tok, hx c m]; simp
  rw [valueOf, valueSum]; split; · exact op
  values [(P.vals H).1, (P.vals H).2.1, sm]
  split_ifs <;> simp
theorem project_forced [Reach] (ok : S.ok) (o : L.ok S) {L' r} (P : Packed B L' W a s r t) (T : Told S L B W i) (F : Facts S L (W.weights i)) (h : (project S L B i).Hold W) (H : Here B a s r e) (ht : t < 32 * B.longest)
    (hf : ∀ j < S.code.features, ∀ c < S.code.columns, W ⟨.cell, i - 1, "stream/features"⟩ [a, s, r, S.code.columns * j + c] = S.code.feature (fun c => (X t).code c / 8) j c)
    (hx : ∀ c < Dims.width, W ⟨.cell, i - 1, "stream/x"⟩ [a, s, r, c] = halfSteps (S.code.bits + 3) L.before ((X t).code c) ∧ |halfSteps (S.code.bits + 3) L.before ((X t).code c)| ≤ 2 ^ 14 + 7) :
    ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, W ⟨.cell, i, "q"⟩ [a, s, r, g, h, p, c] = query S L (W.weights i) X t g h p c ∧ W ⟨.cell, i, "k"⟩ [a, s, r, h, p, c] = key S L (W.weights i) X t h p c ∧
      W ⟨.cell, i, "v"⟩ [a, s, r, h, p, c] = value S L (W.weights i) X t h p c := fun g hg k hk => by
  have hW := T.plain; have bv {p c} := F.value X (p := p) (c := c) o t (fun c m => (hx c m).2) hk; have o := (of_decide_eq_true o).1
  have at4 (p) (hp : p < 2) (c) (hc : c < 64) : ∃ e, Here B a s r e ∧ e gA = g ∧ e hA = k ∧ e pA = p ∧ e cA = c :=
    ⟨_, (((H.update gA (i := g) (by simp; omega)).update hA (i := k) (by simp; omega)).update pA (i := p) (by simp; omega)).update cA (i := c) (by simp; omega), by simp⟩
  have sm {e} (H : Here B a s r e) (key) {us} (ho) : (sumsOf S B i key us).val W e = sums S (W.weights i) X key t (us.map e) := val_line H ho hf
  have op {e} (H : Here B a s r e) (key) : (openedOf S B i key).val W e = opened S (W.weights i) X key t [e hA, e pA, e cA] := by
    values [openedOf, (P.vals H).1, (P.vals H).2.1, sm H key (us := [hA, pA, cA]) (by simp), opened]
    split_ifs <;> simp
  have st (R : L.rotary) (p) (hp : p < 2) (c) (hc : c < 64) : W ⟨.cell, i, "q/sum"⟩ [a, s, r, g, k, p, c] = sums S (W.weights i) X "q" t [g, k, p, c] ∧
      W ⟨.cell, i, "k/sum"⟩ [a, s, r, k, p, c] = opened S (W.weights i) X "k" t [k, p, c] := by
    obtain ⟨e, H, rfl, rfl, rfl, rfl⟩ := at4 p hp c hc
    have z : Zero _ W e := ((h e H.ok).of_all (.tail _ (.tail _ (.head _)))).zero
    values [R, if_true, H.tok, op H, sm H "q" (us := [gA, hA, pA, cA]) (by simp)] at z
    exact ⟨eq_of_small z.2.1 (hW.small ..) ((F.sums X t hg hk hp hc).trans (Dims.most_le.2.trans (by norm_num))), eq_of_small z.2.2 (hW.small ..) ((F.opened X t (by simp) (.inl rfl) hk hp hc).trans (Dims.most_le.2.trans (by norm_num)))⟩
  intro p hp c hc
  obtain ⟨e, H, rfl, rfl, rfl, rfl⟩ := at4 p hp c hc
  have tn : (turned L B i "q" [gA, hA] (sumsOf S B i "q" [gA, hA, pA, cA])).val W e = L.q.scale.getD (64 * (Dims.heads * e gA + e hA) + e cA) 0 * rotated S L t (fun p => sums S (W.weights i) X "q" t [e gA, e hA, p, e cA]) (e pA) (e cA) ∧
      (turned L B i "k" [hA] (openedOf S B i "k")).val W e = L.k.scale.getD (64 * e hA + e cA) 0 * rotated S L t (fun p => opened S (W.weights i) X "k" t [e hA, p, e cA]) (e pA) (e cA) := by
    by_cases R : L.rotary
    · values [turned, R, if_true, String.reduceAppend, H.tok, val_given, val_angle P H, T.turn t ht _ hc, (T.scale _ hg _ hk).2 _ hc, rotated, st R _ hp _ hc, st R 0 (by omega) _ hc, st R 1 (by omega) _ hc]
      rcases show e pA = 0 ∨ e pA = 1 by omega with p | p <;> simp [p]
    · values [turned, R, Bool.false_eq_true, if_false, val_given, (T.scale _ hg _ hk).2 _ hc, rotated, op H, sm H "q" (us := [gA, hA, pA, cA]) (by simp)]
  have q := queries_forced ((h e H.ok).of_all (.head _)) (of_decide_eq_true o.1).2.2.1 (tn.1 ▸ (abs_rotated ok o.1 hp fun _ m => F.sums X t hg hk m hc).1.trans (by norm_num))
  have vv := val_value (L := L) P H (op H _) fun c m => (hx c m).1
  have kv := keys_forced o.2.2.2.1 ((h e H.ok).of_all (.tail _ (.head _))) (of_decide_eq_true o.2.1).2.2.1 (tn.2 ▸ (abs_rotated ok o.2.1 hp fun _ m => F.opened X t (by simp) (.inl rfl) hk m hc).1.trans (by norm_num))
    (vv ▸ (bv hp hc).trans (by norm_num))
  have z := ((h e H.ok).of_all (.tail _ (.tail _ (.head _)))).zero _ (.head _)
  values [H.tok, vv, tn, keyTable, keys, tab] at z q kv
  rw [kv.2] at z
  exact ⟨q, kv.1, eq_of_small z (hW.small ..) ((Value.abs_of o.2.2.2.1 _).2.trans (by norm_num))⟩
/-- The world holds a row of the stream, with its features. -/
def Streams (S : Settings) (W : World) (i a s t : ℕ) (X : Row) : Prop := (S.outer i).Carried (S.code.bits + 3) W i a s t X ∧
  ∀ j < S.code.features, ∀ c < S.code.columns, W ⟨.cell, i, "stream/features"⟩ [a, s, t, S.code.columns * j + c] = S.code.feature (X.code · / 8) j c
theorem middle_forced [Reach] (ok : S.ok) (k : L.ok S) (hB : B.tiled) (hW : Based (tileData B) W) {L' o} (hL : Lays B L' W) (T : Told S L B W i) (F : Facts S L (W.weights i)) (h1 : (project S L B i).Hold W)
    (h2 : (L.soft.attention B i [gA, hA] [pA, cA] [hA, pA, cA] (scoreOf L B i) (given i "o" (each [gA, hA]))).Hold W) (h3 : ∀ e, Ok e → prime ∣ (output L B i).val W e)
    (H : Here B a s (o + t) e) (st : B.start L' a s (o + t) = o) (hX : ∀ r ≤ t, Streams S W (i - 1) a s (o + r) (X r)) (hb : L.before = (S.outer (i - 1)).less) :
    ∀ c < Dims.width, W ⟨.cell, i, "middle"⟩ [a, s, o + t, c] = middle S L (W.weights i) X t c ∧ |middle S L (W.weights i) X t c| ≤ L.middle := by
  have sp := H.span hB
  have sp' := H.start hB hL.admits st
  have k' := of_decide_eq_true k
  have pr (r) (hr : r ≤ t) := (H.move (r := o + r) (by omega)).elim fun e H => project_forced (X := X) (t := r) ok k
    ⟨hB, hL, by rw [start_between (t := o + t) (by omega) (by omega), st, Nat.add_sub_cancel_left]⟩ T F h1 H (by omega) (hX r hr).2 (hb ▸ (hX r hr).1.x)
  have att {e} (H : Here B a s (o + t) e) := Soft.attention_forced k'.1.2.2.2.2.1 hB hW hL h2 H rfl st (by simp) (S := score S L (W.weights i) X t (e gA) (e hA)) (V := (value S L (W.weights i) X · (e hA) (e pA) (e cA)))
    (fun k hk j hj m => by
      have := sum_tile hB hW H hk hj (x := (held i "q" (tok B [gA, hA, pA, cA]) * held i "k" (earlier B [hA, pA, cA])).sums [pA, cA])
      have sp := H.span hB
      have H' := (H.atKey hB hk hj).update (Axis.keyspan B) (i := k) (by simp; omega)
      rw [scoreOf, Ex.val_mul, Ex.val_num, score]
      refine congrArg _ ((Eq.trans (by simp [triangle, datum, mul_sum, mul_assoc]) this).trans (H'.sum pA rfl fun p hp H' => H'.sum cA rfl fun c hc H' => ?_))
      have := pr (32 * k + j - o) (by omega)
      rw [Nat.add_sub_cancel' m.1] at this
      values [List.foldr_nil, H'.tok, vals_earlier, H'.card, H'.slot]
      simp [atKey, (pr t le_rfl _ (gA_lt H.ok) _ (hA_lt H.ok) p hp c hc).1, (this 0 Dims.sizes.2.1.1 _ (hA_lt H.ok) p hp c hc).2.1])
    (fun r m => F.score ok X k _ _ (gA_lt H.ok) (hA_lt H.ok))
    (fun r m => ⟨(pr r m 0 Dims.sizes.2.1.1 _ (hA_lt H.ok) _ (Nat.lt_succ_of_le (H.ok pA)) _ (Nat.lt_succ_of_le (H.ok cA))).2.2, (Value.abs_of k'.1.2.2.2.1 _).2⟩)
    (by values [val_given, (T.scale _ (gA_lt H.ok) _ (hA_lt H.ok)).1]; exact within_le k'.1.2.2.2.2.2.1 _)
  have att (g) (hg : g < Dims.queries) (k) (hk : k < Dims.heads) (p) (hp : p < 2) (c) (hc : c < 64) := by
    have := att ((((H.update gA (i := g) (by simp; omega)).update hA (i := k) (by simp; omega)).update pA (i := p) (by simp; omega)).update cA (i := c) (by simp; omega))
    simp at this
    rw [(T.scale g hg k hk).1] at this
    exact this
  intro c hc
  have x := (hX t le_rfl).1; have y := hb ▸ x.x c hc
  have b : |middle S L (W.weights i) X t c| ≤ L.middle := abs_add_le' ((abs_mul_le x.carry.2 y.2).trans (by norm_num)) (abs_mul_le le_rfl
    ((abs_sum_le fun g hg => abs_sum_le fun k hk => abs_sum_le fun p hp => abs_sum_le fun d hd => abs_mul_le (att g hg k hk p hp d hd).2 (F.o c hc g hg k hk p hp d hd)).trans_eq (by push_cast; ring)))
  have H := H.update channel (i := c) (by simp; omega)
  have z := h3 _ H.ok
  have sm : (((held i "o/value" (tok B [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]).val W _ = ∑ g ∈ range Dims.queries, ∑ h ∈ range Dims.heads, ∑ p ∈ range 2, ∑ k ∈ range 64,
      L.soft.attend (L.scale.getD (Dims.heads * g + h) 0) (score S L (W.weights i) X t g h) (value S L (W.weights i) X · h p k) t * W.weights i "o" [c, g, h, p, k] :=
    H.sum gA gA_size fun g hg H => H.sum hA hA_size fun k hk H => H.sum pA rfl fun p hp H => H.sum cA rfl fun d hd H => by
      values [List.foldr_nil, H.tok]
      simp [(att g hg k hk p hp d hd).1]
  values [output, sm, H.tok, x.carry.1, y.1] at z
  exact ⟨eq_of_small z (hW.small ..) (b.trans (k'.2.2.2.1.trans (by norm_num))), b⟩
end KL.Ten
