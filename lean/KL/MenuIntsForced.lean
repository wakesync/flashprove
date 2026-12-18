-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuIntsForced.lean: the rules of an integer layer force it, at any sizes within the rooms (after LlamaForced). -/
import KL.MenuInts
import KL.LlamaForced
set_option linter.unusedSectionVars false
namespace KL.Sized
open Finset Function Spec KL.Ints
open Nemotron hiding Row Layer cell line
open Llama (Dial Dial.cells Dial.Sound turnBits turn_is soft attended pA cA member sigmoidAt shares Packed sum_tile code_bits)
variable [Z : Shape] [Reach] [Dial] {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {D : Data} {X : ℕ → Row} {m w : Layer}

theorem sum_le {n k : ℕ} {f : ℕ → ℤ} {A : ℤ} (h : n < k) (hf : ∀ j < n + 1, |f j| ≤ A) : |∑ j ∈ range (n + 1), f j| ≤ k * A :=
  (abs_sum_le hf).trans (mul_le_mul_of_nonneg_right (by omega) ((abs_nonneg _).trans (hf 0 (by omega))))
structure Half (w : Layer) (name : String) (top : ℕ) (under : List ℕ) : Prop where
  gate : ∀ g ≤ top, ∀ j < 128, ∀ f < 2, ∀ c < Z.c + 1, |w (name ++ "gate") (under ++ [g, j, f, c])| ≤ 128
  up : ∀ g ≤ top, ∀ j < 128, ∀ f < 2, ∀ c < Z.c + 1, |w (name ++ "up") (under ++ [g, j, f, c])| ≤ 128
  down : ∀ c < Z.c + 1, ∀ g ≤ top, ∀ j < 128, |w (name ++ "down") (under ++ [c, g, j])| ≤ 512
  times : ∀ g ≤ top, 0 ≤ w ("words/" ++ name ++ "times") [g] ∧ w ("words/" ++ name ++ "times") [g] ≤ 127
  counts : ∀ g ≤ top, |w ("words/" ++ name ++ "counts") [g]| ≤ 2 ^ 22
  short : Llama.Short w name top
structure Facts (m w : Layer) : Prop where
  ok : Z.ok
  q : ∀ g < Z.g + 1, ∀ h < Z.h + 1, ∀ p < 2, ∀ c < 64, ∀ f < 3, ∀ d < Z.c + 1, |w "q" [g, h, p, c, f, d]| ≤ 128
  kv : ∀ key ∈ ["k", "v"], ∀ h < Z.h + 1, ∀ p < 2, ∀ c < 64, |w ("first_" ++ key) [h, p, c]| ≤ 2 ^ 22 ∧ ∀ f < 3, ∀ d < Z.c + 1, |w key [h, p, c, f, d]| ≤ 128
  o : ∀ d < Z.c + 1, ∀ g < Z.g + 1, ∀ h < Z.h + 1, ∀ p < 2, ∀ c < 64, |w "o" [d, g, h, p, c]| ≤ 512
  turn : ∀ t < 32 * Reach.spans, ∀ c < 64, |m "words/cos" [t, c]| ≤ 2 ^ 13 ∧ |m "words/sin" [t, c]| ≤ 2 ^ 13
  turns : word w "words/turns" = 0 ∨ word w "words/turns" = 1
  scaleQ : ∀ g < Z.g + 1, ∀ h < Z.h + 1, ∀ c < 64, |w "words/q" [g, h, c]| ≤ 2 ^ 16
  scaleK : ∀ h < Z.h + 1, ∀ c < 64, |w "words/k" [h, c]| ≤ 2 ^ 16
  scaleO : ∀ g < Z.g + 1, ∀ h < Z.h + 1, |w "words/o" [g, h]| ≤ 2 ^ 44
  boost : |word w "words/boost"| ≤ 2 ^ 22
  weight : |word w "words/weight"| ≤ 2 ^ 22
  keep : |word w "words/keep"| ≤ 2 ^ 22
  inner : inner.Words w
  plain : Half w "" Z.n []
  kind : w "mask/ints/plain" [0] = 1 ∧ w "mask/ints/experts" [0] = 0 ∨ w "mask/ints/plain" [0] = 0 ∧ w "mask/ints/experts" [0] = 1
  live : Bits (m "live/experts" [·]) 512
  runs : w "mask/ints/experts" [0] = 1 → ∀ g < 128, m "mask/routed0*" [g] = if g < Z.r + 1 then 1 else 0
  routed : w "mask/ints/experts" [0] = 1 → ∀ e < 512, (∀ d < Z.c + 1, |w "router" [e, d]| ≤ 2 ^ 15) ∧ Half w "routed_" Z.r [e]
section
theorem abs_line {code : Code} (z : Z.ok) (ok : code.ok) (l : code.length ≤ 3) (n) {w} (h : ∀ j < code.length, ∀ c < Z.c + 1, |w [j, c]| ≤ 128) : |line code n w| ≤ 2 ^ 29 :=
  (abs_sum_le fun j m => sum_le z.1 fun c m' => abs_mul_le (Code.abs_feature ok _ m) (h j m c m')).trans (by omega)
variable (F : Facts m w) (X : ℕ → Row) {t g h p c : ℕ}
include F
theorem Facts.sums (t) (hg : g < Z.g + 1) (hh : h < Z.h + 1) (hp : p < 2) (hc : c < 64) : |sums w X "q" t [g, h, p, c]| ≤ 2 ^ 29 := abs_line F.ok finest_ok le_rfl _ (F.q g hg h hh p hp c hc)
theorem Facts.opened (t) {key} (m : key ∈ ["k", "v"]) (hh : h < Z.h + 1) (hp : p < 2) (hc : c < 64) : |opened w X key t [h, p, c]| ≤ 2 ^ 29 := by
  unfold Sized.opened; split_ifs
  exacts [(F.kv key m h hh p hp c hc).1.trans (by norm_num), abs_line F.ok finest_ok le_rfl _ (F.kv key m h hh p hp c hc).2]
theorem Facts.rotated {y x} (ht : t < 32 * Reach.spans) (hp : p < 2) (hc : c < 64) (hy : ∀ p < 2, |y p| ≤ 2 ^ 29) (hx : |x| ≤ 2 ^ 16) : |x * rotated m w t y p c| ≤ 2 ^ turnBits * 2 ^ 36 :=
  (abs_mul_le hx (abs_add_le' (abs_mul_le (A := 2 ^ 13) (by rcases F.turns with u | u <;> simp [u]; exact (F.turn t ht c hc).1) (hy p hp)) (abs_mul_le (A := 2 ^ 13) (by rcases F.turns with u | u <;> simp [u]; exact (F.turn t ht c hc).2) (B := 2 ^ 29) (by split_ifs <;> (try rw [abs_neg]) <;> apply hy <;> omega)))).trans (by rcases turn_is with p | p <;> norm_num [p])
theorem Facts.score {r} (ht : t < 32 * Reach.spans) (hr : r < 32 * Reach.spans) (hg : g < Z.g + 1) (hh : h < Z.h + 1) : |score m w X t g h r| ≤ 2 ^ 126 :=
  (abs_mul_le F.boost (abs_sum_le fun _ hp => abs_sum_le fun c hc => abs_mul_le (abs_round (F.rotated ht hp hc (fun _ m => F.sums X t hg hh m hc) (F.scaleQ g hg h hh c hc)))
    (abs_round (F.rotated hr hp hc (fun _ m => F.opened X r (by simp) hh m hc) (F.scaleK h hh c hc))))).trans (by norm_num)
end
theorem features_forced (hW : Based D W) (H : Here B a s t e) {code : Code} (ok : code.ok) {f : Var} (hf : f.top + 1 = code.length ∧ 6 < f.name) {key table first} {n : ℕ → ℤ}
    (z : ∀ e, Ok e → prime ∣ (held i key (tok B [f, channel]) - code.rule f (cell i table (tok B [channel])) first).val W e)
    (hb : ∀ c < Z.c + 1, ∀ k < 11, planes W ⟨.cell, i, table⟩ [a, s, t, c] (first + k) = bit (n c) k) :
    ∀ j < code.length, ∀ c < Z.c + 1, W ⟨.cell, i, key⟩ [a, s, t, j, c] = code.feature (n c) j := fun j hj c hc => by
  have H := (H.update f (i := j) (by omega) (by omega)).update channel (i := c) (by simp; omega)
  have z := z _ H.ok
  have u : update (update e f j) channel c f = j := by simp [hf.2.ne']
  rw [Ex.val_sub, Code.val_rule ok (n := n c) (by omega) (by values [H.tok]; exact hb c hc)] at z
  values [H.tok, u] at z
  exact eq_of_small z (hW.small ..) ((Code.abs_feature ok _ hj).trans (by norm_num))
theorem val_line (H : Here B a s t e) {code : Code} {f : Var} (hf : f.top + 1 = code.length ∧ 6 < f.name ∧ f.name < 9) {i' features key} {us : List Var} (ho : ∀ v ∈ us, 8 < v.name) {n : ℕ → ℤ}
    (h : ∀ j < code.length, ∀ c < Z.c + 1, W ⟨.cell, i', features⟩ [a, s, t, j, c] = code.feature (n c) j) :
    ((held i' features (tok B [f, channel]) * weight i key (each (us ++ [f, channel]))).sums [f, channel]).val W e = line code n fun k => W.weights i key (us.map e ++ k) :=
  H.sum f hf.1 (hv := by omega) fun j hj H => H.sum channel rfl fun c hc H => by
    have u : update (update e f j) channel c f = j := by simp [hf.2.1.ne']
    values [List.foldr_nil, H.tok, u, h j hj c hc]
    rw [map_update fun v m => by have := ho v m; simp; omega, map_update fun v m => by have := ho v m; omega]
theorem val_still {L p} (P : Packed B L W a s p t) (H : Here B a s p e) : (still B).val W e = 1 := val_byPosition P.ok P.laid H.ok (.inl rfl) (g := fun _ => 1) fun _ _ _ => rfl
@[simp] theorem not_still {j k} : ⟨.cell, j, k⟩ ∉ (still B).names := fun m => by rcases position_names m with h | ⟨v, h⟩ <;> simp_all
theorem project_forced {L r} (P : Packed B L W a s r t) (hW : Based D W) (F : Facts (W.weights 0) (W.weights i)) (hq : (queryTable B i).own.Hold W) (hk' : (keyTable B i).own.Hold W) (h : (project B i).Hold W) (H : Here B a s r e) (ht : t < 32 * Reach.spans)
    (hf : ∀ j < codeFinest.length, ∀ c < Z.c + 1, W ⟨.cell, i - 1, "stream/features"⟩ [a, s, r, j, c] = codeFinest.feature ((X t).code c / 8) j) :
    ∀ g < Z.g + 1, ∀ h < Z.h + 1, ∀ p < 2, ∀ c < 64, W ⟨.cell, i, "q"⟩ [a, s, r, g, h, p, c] = query (W.weights 0) (W.weights i) X t g h p c ∧ W ⟨.cell, i, "k"⟩ [a, s, r, h, p, c] = key (W.weights 0) (W.weights i) X t h p c ∧
      W ⟨.cell, i, "v"⟩ [a, s, r, h, p, c] = value (W.weights i) X t h p c := fun g hg k hk => by
  have at4 (p) (hp : p < 2) (c) (hc : c < 64) : ∃ e, Here B a s r e ∧ e gA = g ∧ e hA = k ∧ e pA = p ∧ e cA = c :=
    ⟨_, (((H.update gA (i := g) (by simp; omega)).update hA (i := k) (by simp; omega)).update pA (i := p) (by simp; omega)).update cA (i := c) (by simp; omega), by simp⟩
  have sm {e} (H : Here B a s r e) (key) {us} (ho) : (sumsOf B i key us).val W e = sums (W.weights i) X key t (us.map e) := val_line H (by decide) ho hf
  have op {e} (H : Here B a s r e) (key) : (openedOf B i key).val W e = opened (W.weights i) X key t [e hA, e pA, e cA] := by
    values [openedOf, (P.vals H).1, (P.vals H).2.1, sm H key (us := [hA, pA, cA]) (by simp), opened]
    split_ifs <;> simp
  have st (p) (hp : p < 2) (c) (hc : c < 64) : W ⟨.cell, i, "q/sum"⟩ [a, s, r, g, k, p, c] = sums (W.weights i) X "q" t [g, k, p, c] ∧
      W ⟨.cell, i, "k/sum"⟩ [a, s, r, k, p, c] = opened (W.weights i) X "k" t [k, p, c] := by
    obtain ⟨e, H, rfl, rfl, rfl, rfl⟩ := at4 p hp c hc
    have z : Zero _ W e := (h e H.ok).zero
    values [project, H.tok, op H, sm H "q" (us := [gA, hA, pA, cA]) (by simp)] at z
    exact ⟨eq_of_small z.1 (hW.small ..) ((F.sums X t hg hk hp hc).trans (by norm_num)), eq_of_small z.2.1 (hW.small ..) ((F.opened X t (by simp) hk hp hc).trans (by norm_num))⟩
  intro p hp c hc
  obtain ⟨e, H, rfl, rfl, rfl, rfl⟩ := at4 p hp c hc
  have p2 : e pA = 0 ∨ e pA = 1 := by omega
  have tq : (turned B i "q" [gA, hA]).val W e = W.weights i "words/q" [e gA, e hA, e cA] * rotated (W.weights 0) (W.weights i) t (fun p => sums (W.weights i) X "q" t [e gA, e hA, p, e cA]) (e pA) (e cA) := by
    values [turned, val_still P H, mul_one, String.reduceAppend, H.tok, (P.vals H).2.2 0 _ [cA] (by simp), rotated, (st _ hp _ hc).1, (st 0 (by omega) _ hc).1, (st 1 (by omega) _ hc).1]
    rcases p2 with p | p <;> simp [p]
  have tk : (turned B i "k" [hA]).val W e = W.weights i "words/k" [e hA, e cA] * rotated (W.weights 0) (W.weights i) t (fun p => opened (W.weights i) X "k" t [e hA, p, e cA]) (e pA) (e cA) := by
    values [turned, val_still P H, mul_one, String.reduceAppend, H.tok, (P.vals H).2.2 0 _ [cA] (by simp), rotated, (st _ hp _ hc).2, (st 0 (by omega) _ hc).2, (st 1 (by omega) _ hc).2]
    rcases p2 with p | p <;> simp [p]
  have q := queries_forced (hq e H.ok) (by have := turn_is; omega) (tq ▸ (F.rotated ht hp hc (fun _ m => F.sums X t hg hk m hc) (F.scaleQ _ hg _ hk _ hc)).trans (by rcases turn_is with p | p <;> norm_num [p]))
  have kv := keys_forced (hk' e H.ok) (by have := turn_is; omega) (tk ▸ (F.rotated ht hp hc (fun _ m => F.opened X t (by simp) hk m hc) (F.scaleK _ hk _ hc)).trans (by rcases turn_is with p | p <;> norm_num [p]))
    (op H "v" ▸ (F.opened X t (by simp) hk hp hc).trans (by norm_num))
  have z : Zero _ W e := (h e H.ok).zero
  values [project, H.tok, op H, tq, tk, keyTable, keys, tab, Nat.reduceAdd] at z q kv
  have := clamp_range (round (opened (W.weights i) X "v" t [e hA, e pA, e cA]) 8 + 2 ^ 14) 9 6
  rw [kv.2] at z
  exact ⟨q, kv.1, eq_of_small z.2.2 (hW.small ..) (by rw [value, abs_le]; omega)⟩

variable [Dial.Sound]
theorem soft_ok {c n} (h : Dial.cells = some c) (i) : letI : Fold := ⟨true, n⟩; (soft c (topBits i)).ok ∧ (soft c (topBits i)).full c.most := (of_decide_eq_true (Llama.Dial.Sound.out c h)).1 _ (by simp [topBits])
variable [Halved B]
theorem attends_forced (hB : B.tiled) (hW : Based (tiles B) W) {L} (hL : Lays B L W) {o τ} (h : (attends B i).Hold W) (he : Here B a s t e) (ht : t = o + τ) (st : B.start L a s t = o)
    {S V : ℕ → ℤ} (hS : letI := folded B; ∀ k, Near (e B.span) k → ∀ j < 32, o ≤ 32 * k + j ∧ 32 * k + j ≤ t → (scoreOf B i).val W (atKey B e k j) = S (32 * k + j - o)) (hS' : ∀ r ≤ τ, |S r| ≤ 2 ^ 126)
    (hV : ∀ r ≤ τ, W ⟨.cell, i, "v"⟩ [a, s, o + r, e hA, e pA, e cA] = V r ∧ |V r| ≤ 2 ^ 14) (hσ : |W.weights i "words/o" [e gA, e hA]| ≤ 2 ^ 44) :
    W ⟨.cell, i, "o/value"⟩ [a, s, t, e gA, e hA, e pA, e cA] + 128 = attended (W.weights i "words/o" [e gA, e hA]) S V τ ∧ |attended (W.weights i "words/o" [e gA, e hA]) S V τ| ≤ 2 ^ 15 := by
  letI := folded B
  rcases c : Dial.cells with _ | _ <;> simp only [attends, attended, c, Option.elim] at h ⊢
  · exact attention_forced hB hW hL h he ht st (by simp) hS hS' hV hσ
  · have := Ten.Soft.attention_forced (soft_ok c i).1 hB hW hL h he ht st (by simp) hS hS' (fun r m => (hV r m).imp_right (·.trans (by norm_num))) (by values []; exact hσ.trans (by norm_num))
    values [] at this; exact this
theorem middle_forced (hB : B.tiled) (hW : Based (tiles B) W) {L o} (hL : Lays B L W) (F : Facts (W.weights 0) (W.weights i)) (h0 : i ≠ 0) (h : (layer B i).Hold W) (H : Here B a s (o + t) e) (st : B.start L a s (o + t) = o)
    (up : ∀ e, (awake (i - 1)).val W e = 1) (ft : ∀ r ≤ t, ∀ j < codeFinest.length, ∀ c < Z.c + 1, W ⟨.cell, i - 1, "stream/features"⟩ [a, s, o + r, j, c] = codeFinest.feature ((X r).code c / 8) j) (hX : ∀ r ≤ t, (outer (i - 1)).Carried W (i - 1) a s (o + r) (X r)) : ∀ c < Z.c + 1, W ⟨.cell, i, "middle"⟩ [a, s, o + t, c] = middle (W.weights 0) (W.weights i) X t c ∧ |middle (W.weights 0) (W.weights i) X t c| ≤ 2 ^ 63 := by
  letI := folded B
  rw [layer, if_neg h0] at h
  have sp := H.span hB
  have sp' := H.start hB hL.admits st
  have oi : (outer (i - 1)).width = Z.c + 1 := rfl
  have pr (r) (hr : r ≤ t) := (H.move (r := o + r) (by omega)).elim fun e H => project_forced (X := X) (t := r) ⟨hB, hL, by rw [start_between (t := o + t) (by omega) (by omega), st, Nat.add_sub_cancel_left]⟩ hW F (h.of_all (.tail _ (.head _))) (h.of_all (.tail _ (.tail _ (.head _)))) (h.of_all (.tail _ (.tail _ (.tail _ (.head _))))) H (by omega) (ft r hr)
  have att {e} (H : Here B a s (o + t) e) := attends_forced hB hW hL (h.of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) H rfl st (S := score (W.weights 0) (W.weights i) X t (e gA) (e hA)) (V := (value (W.weights i) X · (e hA) (e pA) (e cA)))
    (fun k hk j hj m => by
      have := sum_tile hB hW H hk hj (x := (held i "q" (tok B [gA, hA, pA, cA]) * held i "k" (earlier B [hA, pA, cA])).sums [pA, cA])
      have sp := H.span hB
      have H' := (H.atKey hB hk hj).update (Axis.keyspan B) (i := k) (by simp; omega)
      rw [scoreOf, Ex.val_mul, val_wordOf, score]
      refine congrArg _ ((Eq.trans (by simp [triangle, datum, mul_sum, mul_assoc]) this).trans (H'.sum pA rfl fun p hp H' => H'.sum cA rfl fun c hc H' => ?_))
      have := pr (32 * k + j - o) (by omega)
      rw [Nat.add_sub_cancel' m.1] at this
      values [List.foldr_nil, H'.tok, vals_earlier, H'.card, H'.slot]
      simp [atKey, (pr t le_rfl _ (Nat.lt_succ_of_le (H.ok gA)) _ (Nat.lt_succ_of_le (H.ok hA)) p hp c hc).1, (this 0 (by omega) _ (Nat.lt_succ_of_le (H.ok hA)) p hp c hc).2.1])
    (fun r m => F.score X (by omega) (by omega) (Nat.lt_succ_of_le (H.ok gA)) (Nat.lt_succ_of_le (H.ok hA)))
    (fun r m => ⟨(pr r m 0 (by omega) _ (Nat.lt_succ_of_le (H.ok hA)) _ (Nat.lt_succ_of_le (H.ok pA)) _ (Nat.lt_succ_of_le (H.ok cA))).2.2, by
      have := clamp_range (round (opened (W.weights i) X "v" r [e hA, e pA, e cA]) 8 + 2 ^ 14) 9 6
      simp only [value, abs_le]; omega⟩) (F.scaleO _ (Nat.lt_succ_of_le (H.ok gA)) _ (Nat.lt_succ_of_le (H.ok hA)))
  have att (g) (hg : g < Z.g + 1) (k) (hk : k < Z.h + 1) (p) (hp : p < 2) (c) (hc : c < 64) := by
    have := att ((((H.update gA (i := g) (by simp; omega)).update hA (i := k) (by simp; omega)).update pA (i := p) (by simp; omega)).update cA (i := c) (by simp; omega))
    simp at this
    exact this
  intro c hc
  have x := hX t le_rfl
  have b : |middle (W.weights 0) (W.weights i) X t c| ≤ 2 ^ 63 := (abs_add_le' (abs_mul_le x.carry.2 (x.code c (by omega) ▸ abs_sixteenths (x.bits c (by omega)))) (abs_mul_le F.weight
    (sum_le F.ok.2.1 fun g hg => sum_le F.ok.2.2.1 fun k hk => abs_sum_le fun p hp => abs_sum_le fun d hd => abs_mul_le (att g hg k hk p hp d hd).2 (F.o c hc g hg k hk p hp d hd)))).trans (by norm_num)
  have H := H.update channel (i := c) (by simp; omega)
  have z := (h.of_all (R := block B i) (by simp) _ H.ok).zero _ (.head _)
  have sm : (((held i "o/value" (tok B [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]).val W _ = ∑ g ∈ range (Z.g + 1), ∑ h ∈ range (Z.h + 1), ∑ p ∈ range 2, ∑ k ∈ range 64,
      attended (W.weights i "words/o" [g, h]) (score (W.weights 0) (W.weights i) X t g h) (value (W.weights i) X · h p k) t * W.weights i "o" [c, g, h, p, k] :=
    H.sum gA rfl fun g hg H => H.sum hA rfl fun k hk H => H.sum pA rfl fun p hp H => H.sum cA rfl fun d hd H => by
      values [List.foldr_nil, H.tok]
      simp [(att g hg k hk p hp d hd).1]
  values [output, up, one_mul, sm, H.tok, x.carry.1, x.x c (by omega)] at z
  exact ⟨eq_of_small z (hW.small ..) (b.trans (by norm_num)), b⟩

theorem half_forced (hW : Based D W) (z : Z.ok) {name under gate} {v : Var} (hv : v.name = 16) (top : v.top < 256) (F : Half (W.weights i) name v.top under) (h : (neurons B i name (.on [v]) (.on [member]) gate).own.Hold W) {n}
    (hG : ∀ e, Here B a s t e → prime ∣ gate.val W e - line codeFine n (fun k => W.weights i (name ++ "gate") (under ++ e v :: e member :: k)) ∧
      prime ∣ (held i (name ++ "u") (tok B [v, member])).val W e - line codeFine n fun k => W.weights i (name ++ "up") (under ++ e v :: e member :: k))
    (H : Here B a s t e) {us} (hu : us.map e = under ∧ ∀ v ∈ us, v.name < 16) {v' : Var} (hv' : (v'.name = 16 ∨ v'.name = 39) ∧ v.top ≤ v'.top) :
    ∑ g ∈ range (v.top + 1), (down B i name us v').val W (update e v' g) = half (W.weights i) name (v.top + 1) under n (e channel) ∧
      |half (W.weights i) name (v.top + 1) under n (e channel)| ≤ 2 ^ 83 := by
  have row (g) (hg : g < v.top + 1) (j) (hj : j < 128) := by
    have H := (H.update v (Nat.le_of_lt_succ hg) (by omega)).update member (i := j) (by simp; omega)
    have u : update (update e v g) member j v = g := by rw [update_other (by simp; omega), update_self]
    have hG := hG _ H
    have up := abs_line z fine_ok (by decide) n (w := fun k => W.weights i (name ++ "up") (under ++ g :: j :: k)) (F.up g (by omega) j hj)
    values [H.tok, u] at hG
    have := neurons_forced hW (h _ H.ok) hG.1 ((abs_line z fine_ok (by decide) n (w := fun k => W.weights i (name ++ "gate") (under ++ g :: j :: k)) (F.gate g (by omega) j hj)).trans (by norm_num))
      (by values [H.token, u]; exact eq_of_small hG.2 (hW.small ..) (up.trans (by norm_num))) up (by norm_num)
      (by values [u]; exact F.times g (by omega)) (by values [u]; exact F.short g (by omega))
    values [H.token, u] at this
    exact this
  refine ⟨sum_congr rfl fun g hg => (H.update v' (i := g) (by have := mem_range.1 hg; omega) (by omega)).sum member rfl fun j hj H => ?_, (sum_le top fun g hg => abs_sum_le fun j hj =>
    abs_mul_le (abs_mul_le (F.counts g (by omega)) (row g hg j hj).2) (F.down _ (Nat.lt_succ_of_le (H.ok channel)) g (by omega) j hj)).trans (by omega)⟩
  have u : update (update e v' g) member j v' = g := by rw [update_other (by simp; omega), update_self]
  have u' : update (update e v' g) member j channel = e channel := by rw [update_other (by simp), update_other (by simp; omega)]
  values [H.tok, u, u', (row g (mem_range.1 hg) j hj).1]
  rw [map_update fun v m => by have := hu.2 v m; simp; omega, map_update fun v m => by have := hu.2 v m; omega, hu.1]
def hot (W : World) (i a s t k : ℕ) : ℤ := W.weights 0 "live/experts" [k] * planes W ⟨.cell, i, "choice"⟩ [a, s, t, k] 50
theorem val_picked (H : Here B a s t e) (x : Ex) : (picked B i x).val W e = ∑ k ∈ range 512, hot W i a s t k * x.val W (update e expert k) := H.sum expert rfl fun k _ H => by values [live, choice, hot, H.tok]
theorem pick (H : Here B a s t e) {j} (hj : j < 512) (h : ∀ k < 512, hot W i a s t k = if k = j then 1 else 0) (x : Ex) : (picked B i x).val W e = x.val W (update e expert j) :=
  (val_picked H x).trans (sum_hot hj h fun k => x.val W (update e expert k))
theorem swap_off {n : Nm} (h : n.key ≠ "inner" ∧ n.key ≠ "routed/inner") : swap i n = n := Equiv.swap_apply_of_ne_of_ne (fun c => h.1 (c ▸ rfl)) fun c => h.2 (c ▸ rfl)
theorem swap_weights : World.weights (W ∘ swap i) = W.weights := funext₂ fun _ _ => congrArg W (Equiv.swap_apply_of_ne_of_ne nofun nofun)
theorem swap_planes : planes (W ∘ swap i) ⟨.cell, i, "inner"⟩ = planes W ⟨.cell, i, "routed/inner"⟩ ∧ planes (W ∘ swap i) ⟨.cell, i, "share"⟩ = planes W ⟨.cell, i, "share"⟩ := by
  unfold planes; simp only [comp, swap_off (n := ⟨.cell, i, "share"⟩) (by simp)]; simp [swap]
theorem router_forced (hW : Based numbers W) (F : Facts (W.weights 0) (W.weights i)) (hr : W.weights i "mask/ints/experts" [0] = 1) (h : (router B i).Hold W) (h' : (routedInner B i).own.Hold W) (H : Here B a s t e) {code : ℕ → ℤ}
    (hc : ∀ c < Z.c + 1, code c = spell (planes W ⟨.cell, i, "routed/inner"⟩ [a, s, t, c]) 29 14) :
    (first (logit (W.weights 0) (W.weights i) code) 511 < 512 ∧ ∀ k < 512, hot W i a s t k = if k = first (logit (W.weights 0) (W.weights i) code) 511 then 1 else 0) ∧
    ∀ j < codeFine.length, ∀ c < Z.c + 1, W ⟨.cell, i, "routed/features"⟩ [a, s, t, j, c] = codeFine.feature (shared (W.weights 0) (W.weights i) code c) j := by
  have sh := (h e H.ok).bitsOf (.head _)
  have z : Zero _ W e := (h e H.ok).zero
  have v := Placed.value (c := sigmoidAt) sigmoid_ok sh (by decide) (by decide) (zero_cons.1 (zero_cons.1 (zero_cons.1 (zero_cons.1 z).2).2).2).2 (f := share) (by decide)
  have v' := (Placed.abs_form (c := sigmoidAt) sh (by decide) (f := share) (n := 48) (by decide) le_rfl).trans (show _ ≤ 2 ^ 20 by decide)
  have best : |(_ : ℤ) + 2 ^ 31| ≤ 2 ^ 32 + 2 ^ 32 * 2 ^ 8 := Placed.abs_argument (c := sigmoidAt) sh (by decide) (n := 8) (by decide)
  have ar {e'} (H' : Here B a s t e') : (sigmoidAt.argument (shares B i)).val W e' = (sigmoidAt.argument (shares B i)).val W e := by
    values [Placed.argument, Placed.overOf, Placed.underOf, shares, H.tok, H'.tok]
  generalize (sigmoidAt.argument (shares B i)).val W e = x at v best ar
  values [shares, H.tok] at v v'
  have inn (c) (m : c < Z.c + 1) := by
    have H := H.update inner.channel (i := c) (by simp [inner]; omega)
    have := inner.routed_forced (W := W ∘ swap i) (D := []) ⟨fun _ => hW.small _, nofun⟩ H (Rules.at_as.1 (h' _ H.ok)) (by values [shares, H.tok, swap_planes.2]; exact v') (code := code c) (by rw [update_self, swap_planes.1]; exact hc c m)
    values [shares, H.tok, swap_planes.1, swap_planes.2, v, comp_apply, swap_off (n := ⟨.cell, i, "inner/x"⟩) (by simp)] at this
    exact this
  have lg (k) (m : k < 512) : |∑ c ∈ range (Z.c + 1), sixteenths (code c) * W.weights i "router" [k, c]| ≤ 2 ^ 43 := (sum_le F.ok.1 fun c hc => abs_mul_le (inn c hc).1.2 ((F.routed hr k m).1 c hc)).trans (by norm_num)
  have ch (k) (m : k < 512) : Bits (planes W ⟨.cell, i, "choice"⟩ [a, s, t, k]) 51 := by
    have H := H.update expert (i := k) (by simp; omega)
    have := (h _ H.ok).bitsOf (.tail _ (.head _))
    values [choice, H.tok] at this; exact this
  have bits : Bits (hot W i a s t) 512 := fun k m => by unfold hot; rcases F.live k m with u | u <;> simp [show W.weights 0 _ [k] = _ from u, ch k m 50]
  values [router, val_picked H, mul_one] at z
  have := bits.sum
  obtain ⟨j, hj, one⟩ := bits.one_hot (sub_eq_zero.1 (zero_of_le z.2.1 (by omega) (by omega)))
  have gap (k) (m : k < 512) : 0 ≤ 512 * (x - logit (W.weights 0) (W.weights i) code k) + k - j ∧ (k = j → x = logit (W.weights 0) (W.weights i) code k) := by
    rw [abs_le] at best
    have o := one k m
    rcases F.live k m with u | u <;> simp only [logit, hot, show W.weights 0 _ [k] = _ from u, zero_ne_one, if_false, if_true, zero_mul, one_mul] at o ⊢
    · exact ⟨by omega, fun q => by simp [q] at o⟩
    have H := H.update expert (i := k) (by simp; omega)
    have z : Zero _ W _ := (h _ H.ok).zero
    have nu {e} (he : Ok e) : (datum "number" [expert]).val W e = e expert := hW.datum he (.head _)
    have s1 := H.sum (W := W) channel (x := inner.innerX B i * weight i "router" (each [expert, channel])) (f := fun c => sixteenths (code c) * W.weights i "router" [k, c]) (n := Z.c + 1) rfl
      fun c hc H => by values [Norm.innerX, show inner.channel = channel from rfl, H.tok, (inn c hc).1.1]; simp
    have s2 := (pick H hj one (datum "number" [expert])).trans (nu (H.ok.update (Nat.le_of_lt_succ hj)))
    values [router, s1, s2, ar H, nu H.ok] at z
    values [choice, live, H.tok, o, show W.weights 0 _ [k] = _ from u, one_mul] at z
    have := (ch k m).spell 0 50
    have := abs_le.1 (lg k m)
    have := zero_of_le z.2.2.1 (by omega) (by omega)
    refine ⟨by omega, fun q => ?_⟩
    have := zero_of_le (by simpa [q] using z.1) (by subst q; omega) (by subst q; omega)
    subst q; omega
  have e1 := (gap j hj).2 rfl
  have e2 : first (logit (W.weights 0) (W.weights i) code) 511 = j := first_eq (by omega) (fun k m => by have := gap k (by omega); omega) fun k m => by have := gap k (by omega); omega
  refine ⟨e2 ▸ ⟨hj, one⟩, features_forced hW H fine_ok (f := two) (by decide) (table := "routed/inner") (first := 67) (fun e he => (h e he).zero _ (.tail _ (.tail _ (.tail _ (.head _))))) fun c m k hk => ?_⟩
  rw [shared, largest, e2, ← e1]
  exact (inn c m).2 k hk
theorem norms_ok (z : Z.ok) (i) : (outer i).ok (2 ^ 88) ∧ inner.ok (2 ^ 63) := by
  have k {N : Ints.Norm} {A} (h : N.ok A) : Norm.ok { N with width := Z.c + 1 } A := decide_eq_true ⟨decide_eq_true ⟨Nat.succ_pos _, z.1, (of_decide_eq_true (of_decide_eq_true h).1).2.2⟩, (of_decide_eq_true h).2⟩
  exact ⟨k (Llama.outer_is _).2.2.2.2, k (by decide)⟩
theorem words_off : (inner.words B i "middle" 0).as (swap i) = inner.words B i "middle" 0 :=
  Rules.as_off fun n m => swap_off (of_decide_eq_true (List.all_eq_true (p := fun n : Nm => n.key ≠ "inner" ∧ n.key ≠ "routed/inner").1 (by computes) n m))
theorem block_forced (hW : Based numbers W) (F : Facts (W.weights 0) (W.weights i)) (h1 : (inner.words B i "middle" 0).Hold W) (h3 : (plainTable B i).own.Hold W) (h5 : (block B i).Hold W)
    (hp : W.weights i "mask/ints/plain" [0] = 1 → (inner.inner B i none).own.Hold W) (hx : W.weights i "mask/ints/experts" [0] = 1 → (routing B i).Hold W) (H : Here B a s t e) {V : ℕ → ℤ}
    (hV : ∀ c < Z.c + 1, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V c ∧ |V c| ≤ 2 ^ 63) :
    ∀ c < Z.c + 1, W ⟨.cell, i, "end"⟩ [a, s, t, c] = ending (W.weights 0) (W.weights i) V c ∧ |ending (W.weights 0) (W.weights i) V c| ≤ 2 ^ 88 := fun c hc => by
  have rc (hr) := inner.inner_forced (W := W ∘ swap i) (V := V) (norms_ok F.ok 0).2 (by rw [swap_weights]; exact F.inner) H (fun e he => Rules.at_as.1 (by rw [words_off]; exact h1 e he))
    (fun e he => Rules.at_as.1 ((hx hr).of_all (.head _) e he)) (by rw [comp_apply, swap_off (by simp)]; exact hV)
  rw [swap_weights, swap_planes.1] at rc
  have ft : ∀ j < codeFine.length, ∀ c < Z.c + 1, W ⟨.cell, i, "inner/features"⟩ [a, s, t, j, c] = codeFine.feature (inner.code (W.weights i) V c / 8) j := by
    have z e he := (h5 e he).zero _ (.tail _ (.head _))
    rcases F.kind with k | k
    · have code := inner.inner_forced (norms_ok F.ok 0).2 F.inner H h1 (hp k.1) hV
      exact features_forced hW H fine_ok (f := two) (by decide) (table := "inner") (first := 32) (fun e he => by simpa [switch, k, coded] using z e he) fun c m k hk => by rw [(code c m).2]; exact code_bits (code c m).1 hk le_rfl
    · exact features_forced hW H fine_ok (f := two) (by decide) (table := "routed/inner") (first := 32) (fun e he => by simpa [switch, k, coded] using z e he) fun c m _ hk => by rw [(rc k.2 c m).2]; exact code_bits (rc k.2 c m).1 hk le_rfl
  have pl {e} (H : Here B a s t e) (key) : (plainSum B i key).val W e = _ := val_line H (f := two) (us := [dense, member]) (by decide) (by simp) ft
  have H := H.update channel (i := c) (by simp; omega)
  have p := half_forced hW F.ok (v := dense) rfl F.ok.2.2.2.1 F.plain h3 (n := (inner.code (W.weights i) V · / 8)) (fun e H => ⟨by simp [pl H], by
    have := (h5 e H.ok).zero _ (.tail _ (.tail _ (.head _))); simpa [pl H] using this⟩) H (us := []) (by simp) (v' := dense) (by simp)
  have z := (h5 _ H.ok).zero _ (.tail _ (.tail _ (.tail _ (.head _))))
  have k := abs_add_le' (abs_mul_le F.keep (hV c hc).2) p.2
  rcases F.kind with ⟨-, hr⟩ | ⟨-, hr⟩
  · values [switch, String.reduceAppend, hr, Ex.val_sum, p.1, H.tok, (hV c hc).1, ending, zero_mul, add_zero] at z k ⊢
    exact ⟨eq_of_small z (hW.small ..) (k.trans (by norm_num)), k.trans (by norm_num)⟩
  have h4 := (hx hr).of_all (.tail _ (.tail _ (.head _))); have r := F.ok.2.2.2.2
  obtain ⟨⟨hj, one⟩, rf⟩ := router_forced hW F hr (h4.of_all (.head _)) ((hx hr).of_all (.head _)) H fun c m => (rc hr c m).2
  have rs {e} (H : Here B a s t e) (key) : (routedSum B i key).val W e = _ :=
    (pick H hj one _).trans (val_line (H.update expert (Nat.le_of_lt_succ hj)) (f := two) (us := [expert, group, member]) (by decide) (by simp) rf)
  have q := half_forced hW F.ok (v := group) rfl (by simp; omega) (F.routed hr _ hj).2 ((hx hr).of_all (.tail _ (.head _))) (n := shared (W.weights 0) (W.weights i) (inner.code (W.weights i) V)) (fun e H => by
    have z : Zero _ W e := (h4.of_all (.tail _ (.head _)) e H.ok).zero
    simpa [rs H] using z) (H.update expert (Nat.le_of_lt_succ hj)) (us := [expert]) (by simp) (v' := groups) (by simp; omega)
  rw [update_other (by simp)] at q
  have ov (e x) : (overGroups x).val W e = ∑ g ∈ range (group.top + 1), x.val W (update e groups g) := by
    rw [overGroups, Ex.val_sum, sum_congr rfl fun g m => by values [F.runs hr g (mem_range.1 m), ite_mul, one_mul, zero_mul]; rfl, ← sum_filter]
    exact sum_congr (by ext; simp; omega) fun _ _ => rfl
  values [switch, String.reduceAppend, hr, pick H hj one, ov, Ex.val_sum, p.1, q.1, H.tok, (hV c hc).1, ending, one_mul] at z k q ⊢
  have k := (abs_add_le' k q.2).trans (show _ ≤ 2 ^ 88 by norm_num)
  exact ⟨eq_of_small z (hW.small ..) (k.trans (by norm_num)), k⟩
end KL.Sized
