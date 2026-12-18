-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenForced.lean: the rules force the function, under any settings that pass. After KL/LlamaForced. -/
import KL.TenFront
import KL.TenLine
import KL.TenCurve
namespace KL.Ten
open Finset Function Spec Ints
open Nemotron (tok each update_other val_two row row_eq)
open Llama (pA cA member shares apart)
variable {W : World} {e : Env} {B : Batch} {a s t i sum : ℕ} {D : Data} {S : Settings} {L : Block} {R : Router} {K : Coding} {H : Half} {name : String}

theorem Half.told (ok : H.ok sum) (h : Based (H.data sum i name) W) {g} (hg : g < H.groups.size) : (∀ f < 3, ∀ k ≤ H.planes, W ⟨.data, i, name ++ "silu"⟩ [g, f, k] = H.coef sum g f k) ∧
    W ⟨.data, i, name ++ "counts"⟩ [g] = H.count g ∧ let x := W ⟨.data, i, name ++ "times"⟩ [g]; (0 ≤ x ∧ x ≤ 127) ∧ 96 = (1 + x) * (H.group g).gate := by
  refine ⟨fun _ _ _ _ => h.data _ (.head _) _ (by simp; omega), h.data _ (.tail _ (.tail _ (.head _))) _ (by simp; omega), ?_⟩
  have d := (of_decide_eq_true ((of_decide_eq_true ok).2.2.2 g hg).1).1
  have := Nat.div_pos (Nat.le_of_dvd (by omega) d) (Nat.pos_of_dvd_of_pos d (by omega)); have := Nat.div_le_self 96 (H.group g).gate
  rw [h.data _ (.tail _ (.head _)) [g] (by simp; omega)]
  exact ⟨by simp only [List.headD_cons]; omega, by simp only [List.headD_cons, add_sub_cancel]; exact_mod_cast (Nat.div_mul_cancel d).symm⟩
theorem half_forced [Dims] (ok : H.ok sum) (hs : sum ≤ 2 ^ 28) (hW : Based (H.data sum i name) W) {P under gate} (F : H.Facts P (W.weights i) name under)
    (h : (H.table B i name gate).own.Hold W) {f : (List ℕ → ℤ) → ℤ} (hn : ∀ key y, P key y → |f y| ≤ H.limit sum key)
    (hG : ∀ e, Here B a s t e → prime ∣ gate.val W e - f (fun k => W.weights i (name ++ "gate") (under ++ e H.axis :: e member :: k)) ∧
      prime ∣ (H.on B i name "u").val W e - f fun k => W.weights i (name ++ "up") (under ++ e H.axis :: e member :: k))
    (he : Here B a s t e) {us} (hu : us.map e = under ∧ ∀ v ∈ us, v.name < 16) :
    (H.down B i name us).val W e = H.adds f (W.weights i) name under (e channel) ∧ |H.adds f (W.weights i) name under (e channel)| ≤ H.most sum := by
  have o := of_decide_eq_true ok
  have row (g) (hg : g < H.groups.size) (j) (hj : j < 128) : let y := H.neuron g (f fun k => W.weights i (name ++ "gate") (under ++ g :: j :: k)) (f fun k => W.weights i (name ++ "up") (under ++ g :: j :: k))
      W ⟨.cell, i, name ++ "h"⟩ [a, s, t, g, j] = y ∧ |y| ≤ H.peak sum g * sum / 2 ^ H.shift + 2 := by
    have he := (he.update H.axis (i := g) (by simp; omega)).update member (i := j) (by simp; omega)
    have u : update (update e H.axis g) member j H.axis = g := by simp
    have hG := hG _ he
    have T := H.told ok hW hg; have og := o.2.2.2 g hg
    have gt := hn _ _ (F.short "gate" (by simp) g hg j hj); have up := (hn _ _ (F.short "up" (by simp) g hg j hj)).trans (H.limit_up _); have := H.limit_le hs "gate"
    values [Half.on, he.tok, u] at hG
    have := neurons_forced o.1 hW (h _ he.ok) hG.1 (by omega) (by values [he.token, u]; exact eq_of_small hG.2 (hW.small ..) (by omega)) (by omega) (by values [val_given, u]; exact T.2.2.1)
      (x := (H.group g).gate * _) (by values [val_given, u]; rw [← mul_assoc, ← T.2.2.2]) (c := H.coef sum g) fun f m => ⟨fun k m' => by values [val_given, u]; exact T.1 f m k m', og.2.2 f m⟩
    values [he.token, u] at this
    rw [Half.neuron, ← H.curve_eq o.1 og.1 og.2.1 ((abs_mul_le (Nat.abs_cast _).le gt).trans_eq (by push_cast; ring))]
    exact ⟨this, (abs_round (A := H.peak sum g * sum / 2 ^ H.shift + 1) ((abs_mul_le (Steps.abs_curve ..) up).trans (mul_comm _ (2 ^ H.shift : ℤ) ▸ (Int.lt_ediv_add_one_mul_self _ (two_pow_pos _)).le))).trans_eq (add_assoc ..)⟩
  refine ⟨he.sum _ (by simp; omega) fun g hg he => he.sum member rfl fun j hj he => ?_, (abs_sum_le_sum_abs ..).trans (sum_le_sum fun g hg => have hg := mem_range.1 hg; abs_sum_le fun j hj =>
    abs_mul_le (abs_mul_le le_rfl (row g hg j hj).2) (F.down _ (channel_lt he.ok) g hg j hj))⟩
  values [List.foldr_nil, Half.on, he.tok, val_given]
  rw [map_update fun v m => by have := hu.2 v m; simp; omega, map_update fun v m => by have := hu.2 v m; simp; omega, hu.1]
  simp [(row g hg j hj).1, (H.told ok hW hg).2.1]
theorem pick [Dims] (he : Here B a s t e) {j} (hj : j < Dims.experts) (h : ∀ k < Dims.experts, planes W ⟨.cell, i, "choice"⟩ [a, s, t, k] R.gap = if k = j then 1 else 0) (x : Ex) : (R.picked B i x).val W e = x.val W (update e expert j) :=
  (he.sum expert expert_size fun k _ H => by values [choice, H.tok]).trans (sum_hot hj h fun k => x.val W (update e expert k))
theorem Router.keeps (ok : R.ok) : (R.sigmoid.ok ∧ R.share.reads R.sigmoid.low R.sigmoid.gates.length) ∧ ∀ x, 0 ≤ R.sigmoid.value R.share x ∧ R.sigmoid.value R.share x ≤ 2 ^ R.bits := by
  have o := (of_decide_eq_true ok).2.2.2.2.2.2.2
  simp only [List.forall_mem_cons] at o
  exact ⟨(of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o.1).1).1).imp_right (· _ (.head _)), fun x => (Curve.everywhere ⟨o.1, o.2.1, o.2.2.1⟩ _).2 _ (.head _)⟩
theorem Router.sizes (k : L.ok S) (hr : R ∈ L.router) : (0 < (R.code L.code).bits ∧ (R.code L.code).bits ≤ 14 ∧ L.code.bits + 3 ≤ 14 ∧ L.inner.less ≤ 2 ∧ L.inner.less ≤ L.code.bits + 3) ∧ 0 < R.cut L.code ∧ R.cut L.code ≤ 21 := by
  obtain ⟨-, ⟨ni, -, b, kr⟩, -⟩ := of_decide_eq_true k
  have := of_decide_eq_true ni; have := ((of_decide_eq_true b).1.2.2 R hr).1; have := of_decide_eq_true (kr R hr); have := (R.code L.code).axes
  unfold cut; split <;> omega
/-- The sums of gate and up keep their bounds. -/
theorem Block.sums (k : L.ok S) (w V) : let code := L.inner.code (L.code.bits + 3) V; (∀ key y, L.Short S L.plain key y → |line L.code (code · / 8) y| ≤ L.plain.limit (S.bound L.plain) key) ∧ ∀ R ∈ L.router,
    let n := R.input L.code w fun c => halfSteps (L.code.bits + 3) L.inner.less (code c); (∀ c < Dims.width, 0 ≤ n c ∧ n c < 2 ^ (R.code L.code).bits) ∧ ∀ key y, L.Short S R.half key y → |R.sum L.code n y| ≤ R.half.limit (S.bound R.half) key := by
  obtain ⟨-, ⟨ni, -, b, kr⟩, -⟩ := of_decide_eq_true k
  have o := of_decide_eq_true ni; have b := (of_decide_eq_true b).1; have inp := (Norm.lengths (V := V) ni (by omega)).1
  refine ⟨fun _ y h => inp.sum (by omega) (by rwa [Block.Short, if_neg b.2.1] at h) (by omega), fun R hr => ?_⟩
  have s := (R.keeps (kr R hr)).2
  unfold Block.Short Router.sum Router.input Router.code Router.cut
  have r := b.2.2 R hr
  split_ifs with n
  · simp only [r.2.2 n, halfSteps_zero]; exact have a := Input.narrow ni (r.2.2 n) (s _) r.1; ⟨a.1, fun _ y h => dot_le a.2 (by omega) h (by omega)⟩
  · rw [r.2.1]; exact have a := Input.share (l := L.inner.less) (by omega) inp (s _); ⟨a.1, fun _ y h => a.sum (by omega) h (by omega)⟩
theorem val_routed [Dims] (H : Here B a s t e) {j n} (hj : j < Dims.experts) (hot : ∀ k < Dims.experts, planes W ⟨.cell, i, "choice"⟩ [a, s, t, k] R.gap = if k = j then 1 else 0) (hn : ∀ c < Dims.width, 0 ≤ n c ∧ n c < 2 ^ (R.code L.code).bits)
    (h : ∀ j < (R.code L.code).features, ∀ c < (R.code L.code).columns, W ⟨.cell, i, "routed/features"⟩ [a, s, t, (R.code L.code).columns * j + c] = (R.code L.code).feature n j c) (key) :
    (routedSum L R B i key).val W e = R.sum L.code n fun k => W.weights i key (j :: e R.half.axis :: e member :: k) := by
  refine (pick H hj hot _).trans ?_
  have H := H.update expert (Nat.le_sub_one_of_lt hj)
  unfold Router.sum; split_ifs with q
  · exact (val_dot H (by simp) (by rwa [Router.code, if_pos q] at hn) (if_pos q) h).trans (by simp)
  · exact (val_line H (by simp) h).trans (by simp [Router.code, q])
theorem gap_sign {n k j : ℕ} {d : ℤ} (h : 0 ≤ n * d + k - j) (m : k < n) : 0 ≤ d ∧ (k < j → 0 < d) :=
  ⟨by_contra fun u => by have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (Int.natCast_nonneg n); omega, fun _ => by_contra fun u => by have := mul_le_mul_of_nonneg_left (not_lt.1 u) (Int.natCast_nonneg n); omega⟩
theorem router_forced (k : L.ok S) (ok : R.ok) (hW : Based (((body S).data B).take 1) W) (F : ∀ e < Dims.experts, ∀ d < Dims.width, |W.weights i "router" [e, d]| ≤ 2 ^ (R.weightBits - 1)) (hr : R ∈ L.router)
    (h : (R.rules B i).Hold W) (h' : (innerTable L B i).own.Hold W) (H : Here B a s t e) {code : ℕ → ℤ} (hc : ∀ c < Dims.width, code c = 2 ^ L.inner.less * spell (planes W ⟨.cell, i, "inner"⟩ [a, s, t, c]) L.inner.shift (L.code.bits + 3 - L.inner.less)) :
    let x c := halfSteps (L.code.bits + 3) L.inner.less (code c); let j := first (logit (W.weights i) x) (Dims.experts - 1)
    (j < Dims.experts ∧ ∀ k < Dims.experts, planes W ⟨.cell, i, "choice"⟩ [a, s, t, k] R.gap = if k = j then 1 else 0) ∧ ∀ c < Dims.width, ∀ k < (R.code L.code).bits,
      planes W ⟨.cell, i, "inner"⟩ [a, s, t, c] (L.inner.shift + (L.code.bits + 3 - L.inner.less) + L.inner.excess + 1 + R.cut L.code + k) = bit (R.input L.code (W.weights i) x c) k := by
  intro y
  rw [innerTable, Option.mem_def.1 hr, Option.map_some] at h'
  have o := of_decide_eq_true ok; have kp := R.keeps ok; have ax := R.sizes k hr; have dz := Dims.sizes
  have sh := (h e H.ok).bitsOf (.head _)
  have z : Zero _ W e := (h e H.ok).zero
  have v : _ = R.sigmoid.value _ _ := Placed.value (c := R.placed) kp.1.1 sh le_rfl ⟨o.2.2.1.trans (by omega), o.2.2.2.1.trans (by omega)⟩ (zero_cons.1 (zero_cons.1 (zero_cons.1 z).2).2).2 kp.1.2
  have best : |_ + R.sigmoid.offset| ≤ 2 ^ R.sigmoid.low + 2 ^ R.sigmoid.low * 2 ^ 20 := Placed.abs_argument sh le_rfl ⟨o.2.2.1, o.2.2.2.1⟩
  have ar {e'} (H' : Here B a s t e') : (R.placed.argument (shares B i)).val W e' = (R.placed.argument (shares B i)).val W e := by
    values [Placed.argument, Placed.overOf, Placed.underOf, shares, H.tok, H'.tok]
  generalize (R.placed.argument (shares B i)).val W e = x at v best ar
  values [shares, H.tok] at v
  have inn (c) (m : c < Dims.width) := by
    have H := H.update channel (i := c) (by simp; omega)
    have := Norm.routed_forced ax.1 hW H ax.2.1 ax.2.2 (h' _ H.ok) (by values [shares, H.tok, v, abs_le]; have := kp.2 x; have := two_pow_le o.2.2.2.2.2.1; omega) (code := code c) (by rw [update_self]; exact hc c m)
    values [shares, H.tok, v] at this
    exact this
  have lg (k) (m : k < Dims.experts) : |logit (W.weights i) y k| ≤ 2 ^ 43 := (abs_sum_le fun c hc => abs_mul_le (inn c hc).1.2 ((F k m c hc).trans (two_pow_le (m := 15) (by omega)))).trans (by omega)
  have ch (k) (m : k < Dims.experts) : Bits (planes W ⟨.cell, i, "choice"⟩ [a, s, t, k]) (R.gap + 1) := by
    have H := H.update expert (i := k) (by simp; omega)
    have := (h _ H.ok).bitsOf (.tail _ (.head _))
    values [choice, H.tok] at this; exact this
  have hot : Bits (fun k => planes W ⟨.cell, i, "choice"⟩ [a, s, t, k] R.gap) Dims.experts := fun k m => ch k m _ (by omega)
  have one := H.sum (W := W) expert (x := (choice B i).plane R.gap) (f := fun k => planes W ⟨.cell, i, "choice"⟩ [a, s, t, k] R.gap) expert_size fun k _ H => by values [choice, H.tok]
  values [Router.rules, one] at z
  have := hot.sum
  obtain ⟨j, hj, hot⟩ := hot.one_hot (sub_eq_zero.1 (zero_of_le z.2.1 (by omega) (by omega)))
  have gap (k) (m : k < Dims.experts) : 0 ≤ Dims.experts * (x - logit (W.weights i) y k) + k - j ∧ (k = j → x = logit (W.weights i) y k) := by
    have H := H.update expert (i := k) (by simp; omega)
    have z : Zero _ W _ := (h _ H.ok).zero
    have nu {e} (he : Ok e) : (datum "number" [expert]).val W e = e expert := hW.datum he (.head _)
    have s1 : _ = logit (W.weights i) y k := H.sum (W := W) channel (x := held i "inner/x" (tok B [channel]) * weight i "router" (each [expert, channel])) channel_size
      fun c hc H => by values [H.tok, (inn c hc).1.1]; simp [y]
    have s2 := (H.sum (W := W) expert (x := datum "number" [expert] * (choice B i).plane R.gap) expert_size fun l _ H => by
      values [choice, H.tok, nu H.ok]; exact mul_comm ..).trans (sum_hot hj hot fun l => l)
    values [Router.rules, s1, s2, ar H, nu H.ok] at z
    values [choice, H.tok, hot k m] at z
    have := (ch k m).spell 0 R.gap
    have := abs_le.1 (lg k m); have := two_pow_le o.1; have := abs_le.1 o.2.1; have := two_pow_le o.2.2.2.2.1
    rw [abs_le] at best
    have := abs_le.1 (abs_mul_le (x := Dims.experts) (A := 1024) (y := x - logit (W.weights i) y k) (B := 2 ^ 70) (by rw [abs_le]; omega) (by rw [abs_le]; omega))
    have := zero_of_le z.2.2.1 (by omega) (by omega)
    refine ⟨by omega, fun q => ?_⟩
    have := zero_of_le (by simpa [q] using z.1) (by subst q; omega) (by subst q; omega)
    subst q; exact sub_eq_zero.1 ((mul_eq_zero (a := (Dims.experts : ℤ))).1 (by omega) |>.resolve_left (by omega))
  have e1 := (gap j hj).2 rfl
  have e2 : first (logit (W.weights i) y) (Dims.experts - 1) = j := first_eq (by omega) (fun k m => by have := gap_sign (gap k (by omega)).1 (by omega); omega) fun k m => by have := gap_sign (gap k (by omega)).1 (by omega); omega
  refine ⟨e2 ▸ ⟨hj, hot⟩, fun c m k hk => ?_⟩
  rw [Router.input, largest, e2, ← e1]
  exact (inn c m).2 k hk
theorem mem_halves [Dims] (hr : R ∈ L.router) : (R.half, "routed_", [expert]) ∈ L.halves := by simp [Block.halves, Option.mem_def.1 hr]
theorem block_forced (k : L.ok S) (hW : Based ((body S).data B) W) (T : Told S L B W i) (F : Facts S L (W.weights i)) (h : (block L B i).Hold W) (H : Here B a s t e) {V : ℕ → ℤ}
    (hV : ∀ c < Dims.width, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V c ∧ |V c| ≤ L.middle) :
    ∀ c < Dims.width, W ⟨.cell, i, "end"⟩ [a, s, t, c] = ending L (W.weights i) V c ∧ |ending L (W.weights i) V c| ≤ 2 ^ 57 := fun c hc => by
  obtain ⟨-, ⟨ni, -, hs, kr⟩, kh, km, ke⟩ := of_decide_eq_true k
  have hs := (of_decide_eq_true hs).2; have k' := k
  have code := Norm.inner_forced ni H (h.of_all (.head _)) (h.of_all (.tail _ (.head _))) fun c m => (hV c m).imp_right (·.trans km)
  have inp := L.sums k (W.weights i) V
  have h5 := h.of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have ft := features_forced hW H (n := (L.inner.code (L.code.bits + 3) V · / 8)) (fun e he => (h5 e he).zero _ (.head _)) fun c m k hk => by rw [(code c m).2]; exact less_bits (code c m).1 (by have := of_decide_eq_true ni; omega) hk
  have pl {e} (H : Here B a s t e) (key) : (plainSum L B i key).val W e = _ := val_line H (us := [L.plain.axis, member]) (by simp) ft
  have H := H.update channel (i := c) (by simp; omega)
  have p := half_forced (kh _ (.head _)) (hs _ (.head _)).1 T.plain (F.halves _ (.head _) _ .nil) (h.of_all (.tail _ (.tail _ (.head _)))) inp.1 (fun e H => ⟨by simp [pl H], by
    have := (h5 e H.ok).zero _ (.tail _ (.head _)); simpa [pl H] using this⟩) H (us := []) (by simp)
  have z := (h5 _ H.ok).zero _ (.tail _ (.tail _ (.head _)))
  have k := abs_add_le' (abs_mul_le (le_refl |L.keep|) (hV c hc).2) p.2
  have h4 := h.of_all (.tail _ (.tail _ (.tail _ (.head _))))
  rcases hr : L.router with _ | R
  · values [hr, Option.elim, p.1, H.tok, (hV c hc).1, ending, add_zero] at z k ke ⊢
    exact ⟨eq_of_small z (hW.small ..) (by omega), k.trans ke⟩
  rw [hr] at h4
  have h6 := Rules.Hold.of_all h4 (.tail _ (.tail _ (.head _)))
  obtain ⟨⟨hj, hot⟩, rf⟩ := router_forced k' (kr R hr) (hW.mono (List.take_subset ..)) (F.router R hr) hr (Rules.Hold.of_all h4 (.head _)) (h.of_all (.tail _ (.head _))) H fun c m => (code c m).2
  have rf := features_forced hW H (fun e he => (h6 e he).zero _ (.head _)) rf
  have rs {e} (H : Here B a s t e) := val_routed H hj hot (inp.2 R hr).1 rf
  have q := half_forced (kh _ (mem_halves hr)) (hs _ (mem_halves hr)).1 (T.routed R hr) (F.halves _ (mem_halves hr) _ (.cons (Nat.le_sub_one_of_lt hj) .nil)) (Rules.Hold.of_all h4 (.tail _ (.head _)))
    (inp.2 R hr).2 (fun e H => by
      have z : Zero _ W e := (h6 e H.ok).zero
      simpa [rs H] using (zero_cons.1 z).2) (H.update expert (Nat.le_sub_one_of_lt hj)) (us := [expert]) (by simp)
  rw [update_other (by simp)] at q
  values [hr, Option.elim, pick H hj hot, p.1, q.1, H.tok, (hV c hc).1, ending] at z k ke q ⊢
  have k := (abs_add_le' k q.2).trans ke
  exact ⟨eq_of_small z (hW.small ..) (k.trans (by norm_num)), k⟩

@[simp] theorem not_angle {j k key} : ⟨.cell, j, k⟩ ∉ (angle B key).names := fun m => by rcases position_names m with h | ⟨v, h⟩ <;> simp_all
theorem tables_one (ok : S.ok) (hD : (body S).data B ⊆ D) {Format} : ∀ x ∈ (body S).tabs B, x.One D Format := by
  intro x m
  obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 m
  have hi := Nat.le_of_lt_succ (List.mem_range.1 hi)
  rcases List.mem_cons.1 m with rfl | m
  · exact Norm.rest_one (S.outer_ok ok hi) (by unfold source; split <;> simp)
  obtain _ | i := i; · cases m
  obtain ⟨⟨q, k, -, v, A, -⟩, ⟨ni, -⟩, kh, -⟩ := of_decide_eq_true (S.block_ok ok hi)
  have half {H : Half} {name sum} (o : H.ok sum) {W e} (he : Ok e) (b : Based (H.data sum (i + 1) name) W) : let x := (given (i + 1) (name ++ "times") (each [H.axis])).val W e; 0 ≤ x ∧ x ≤ 127 := by
    have := he H.axis; have := of_decide_eq_true o
    simpa using (H.told o b (g := e H.axis) (by simp at *; omega)).2.2.1
  simp only [i.succ_ne_zero, if_false, List.cons_append, List.nil_append, List.mem_cons, List.mem_map, Option.mem_toList] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | ⟨R, r, rfl⟩
  · exact queries_one (of_decide_eq_true q).2.2.1 (apart (by unfold turned; split <;> simp [sumsOf, onFeatures, featured, queries, tab, cell]))
  · exact keys_one v (of_decide_eq_true k).2.2.1 (apart (by unfold turned valueOf; split_ifs <;> simp [pow2, openedOf, sumsOf, onFeatures, featured, keys, tab, cell]))
  · letI := B.reach; exact Soft.scores_one A (by simp [scoreOf, triangle, datum])
  · exact Soft.output_one A
  · refine Norm.inner_one ni fun x m => ?_
    obtain ⟨R, r, rfl⟩ := Option.mem_map.1 m
    exact ⟨by have := R.sizes (S.block_ok ok hi) r; dsimp only; omega, fun n m' => by rw [names_form m']; simp [shares, cell]⟩
  · exact neurons_one (of_decide_eq_true (kh _ (.head _))).1 (.inl rfl) (by simp [plainSum, onFeatures, featured, neurons, tab, cell]) (by simp) fun W e he b => half (kh _ (.head _)) he (told (b.mono hD) hi).plain
  · exact neurons_one (of_decide_eq_true (kh _ (mem_halves r))).1 (.inr rfl) (by simp [Half.on, neurons, tab, cell]) (by simp) fun W e he b => half (kh _ (mem_halves r)) he ((told (b.mono hD) hi).routed R r)
theorem carried (ok : S.ok) (hB : B.broad) {L n o τ} {u : ℕ → ℕ → ℤ} (hW : Based ((body S).data B) W) (hL : Lays B L W) (hF : (body S).Format W.weights) (lay : ∀ i ≤ S.layers.size, (@layer S B i B.reach).Hold W) (hn : n ≤ 32 * B.spans)
    (hu : ∀ t < n, ∀ c ≤ channel.top, W embedded [a, s, t, c] = u t c ∧ |u t c| ≤ (2 ^ (S.embedding - 1) : ℕ)) (H : Here B a s (o + τ) e) (ht : o + τ < n) (st : B.start L a s (o + τ) = o) (i) : let X := stream S W.weights (u <| o + ·)
    i ≤ S.layers.size → ∀ r ≤ τ, let M := middle S (S.block i) (W.weights i) (X (i - 1)) r; let V := if i = 0 then u (o + r) else ending (S.block i) (W.weights i) M
      Streams S W i a s (o + r) (X i r) ∧ (∀ c < Dims.width, W ⟨.cell, i, source i⟩ [a, s, o + r, c] = V c ∧ |V c| ≤ 2 ^ 57) ∧ (i ≠ 0 → ∀ c < Dims.width, W ⟨.cell, i, "middle"⟩ [a, s, o + r, c] = M c ∧ |M c| ≤ (S.block i).middle) := by
  have norm {i r e' V} (hi) (H : Here B a s r e') (hV) : Streams S W i a s r ((S.outer i).row (S.code.bits + 3) V) ∧ _ :=
    have x := Norm.outer_forced (S.outer_ok ok hi) hW H ((lay i hi).of_all (.head _)) hV
    ⟨⟨x, features_forced hW H (fun e he => ((lay i hi).of_all (.tail _ (.head _)) e he).zero _ (.head _)) fun c hc k hk => by rw [x.code c hc]; exact less_bits (x.bits c hc) (by have := of_decide_eq_true (S.outer_ok ok hi); omega) hk⟩, hV⟩
  induction i with
  | zero =>
    exact fun hi r hr => (H.move (r := o + r) (by omega)).elim fun e H => and_assoc.1 ⟨norm hi H fun c hc => (hu _ (by omega) c (Nat.le_sub_one_of_lt hc)).imp_right
      (·.trans (by have := of_decide_eq_true ok; exact_mod_cast Nat.pow_le_pow_right two_pos (show S.embedding - 1 ≤ 57 by omega))), (absurd rfl ·)⟩
  | succ i ih =>
    refine fun hi r hr => (H.move (r := o + r) (by omega)).elim fun e H => ?_
    have F := facts ok hF hi; have T := told hW hi; have k := S.block_ok ok hi
    have l {R} (m) := (lay _ hi).of_all (R := R) (.tail _ (.tail _ m))
    rw [if_neg i.succ_ne_zero] at l
    have m := @middle_forced _ _ _ _ _ _ _ _ _ _ B.reach ok k hB.tiled (hW.mono fun _ m => .tail _ (List.mem_append_left _ m)) _ _ hL T F (l (.head _)) (l (.tail _ (.head _))) (fun e he => (l (.tail _ (.tail _ (.head _))) e he).zero _ (.head _)) H
      (st ▸ start_between (t := o + τ) (by omega) (by omega)) (fun r m => (ih (by omega) r (by omega)).1) ((of_decide_eq_true ok).2.2.2.2.2.2 i hi).2
    exact and_assoc.1 ⟨norm hi H (block_forced k hW T F (l (.tail _ (.tail _ (.tail _ (.head _))))) H m), fun _ => m⟩
/-- **Under any settings that pass the check, the function pays its debts for soundness, under any layout.** -/
theorem packs (ok : S.ok) (hB : B.broad) : (body S).Packs B := by
  refine ⟨fun W b h => ⟨W, b, rfl, h⟩, fun _ _ => tables_one ok (List.subset_append_left ..), fun L W u e n hA he based hF h hn hu => ?_⟩
  rw [row_eq]
  intro t o v ht
  obtain ⟨τ, hτ⟩ : ∃ τ, t = o + τ := Nat.exists_eq_add_of_le start_le
  rw [show t - o = τ by omega]
  have H : Here B (e B.card) (e B.slot) t e := ⟨he, rfl, rfl, rfl⟩
  have all (i) (hi : i ≤ S.layers.size) : Streams S W i (e B.card) (e B.slot) t (stream S W.weights v i τ) := hτ ▸ (carried ok hB (based.mono (List.subset_append_left ..)) ⟨based.mono (List.subset_append_right ..), hA⟩ hF
    (fun i hi => h.of_all (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)) hn hu (hτ ▸ H) (hτ ▸ ht) (hτ ▸ rfl) i hi τ le_rfl).1
  refine ⟨fun c (hc : c ≤ S.code.features * S.code.columns - 1) => ?_, fun c hc i (hi : i < S.layers.size + 1) => have x := (all i (by omega)).1.x c ((Nat.lt_succ_of_le hc).trans_eq channel_size); ⟨x.1, x.2.trans (by norm_num), ?_⟩⟩
  · have z := S.code.sizes; have := Nat.mul_pos z.2.2.2.1 z.2.2.1
    have m : c / S.code.columns < S.code.features := (Nat.div_lt_iff_lt_mul z.2.2.1).2 (by omega)
    have := (all _ le_rfl).2 _ m _ (Nat.mod_lt c z.2.2.1)
    rw [Nat.div_add_mod] at this
    simp only [body]
    exact ⟨this, (Coding.abs_feature _ m _).trans (by norm_num)⟩
  simp only [body]
  split_ifs
  · simp
  · have := (all (i - 1) (by omega)).1.capped
    values [Norm.capped, Norm.scale, H.tok, String.reduceAppend]
    exact ⟨this.1, this.2.1, by omega⟩
end KL.Ten
