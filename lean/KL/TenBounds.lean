-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenBounds.lean: features, what the format and the settings' check give, and the sizes of F's numbers. -/
import KL.TenBody
import KL.TenNorm
import KL.IntsOnce
import KL.LlamaForced
namespace KL.Ten
open Finset Function Spec Ints
open Nemotron (tok each update_other val_two)
open Llama (pA cA member)
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {D : Data} {K : Coding} {S : Settings} {L : Block} {w : Layer}

theorem Coding.axes [Dims] (K : Coding) : K.axis.top + 1 = K.features ∧ K.column.top + 1 = K.columns ∧ K.part.top + 1 = K.parts.length ∧ K.columns * K.parts.length = Dims.width ∧
    K.features ≤ 3 ∧ K.columns ≤ Dims.width ∧ 9 ≤ K.bits ∧ K.bits ≤ 14 ∧ K.gauge.length = K.features := by
  have := Dims.sizes.1; cases K <;> refine ⟨rfl, ?_, rfl, ?_, by decide, ?_, by decide⟩ <;> simp only [column, columns, parts, List.length] <;> omega
theorem Coding.off_nonneg (K : Coding) : 0 ≤ K.off := by cases K <;> decide
theorem Coding.coefs (K : Coding) : ∀ j < K.features, (∀ n < K.parts.length, j < (K.parts.getD n []).length ∧ ((K.parts.getD n []).getD j default).2.length = K.bits) ∧
    -128 ≤ ∑ n ∈ range K.parts.length, (((K.parts.getD n []).getD j default).1 + (((K.parts.getD n []).getD j default).2.map (min 0)).sum) ∧
    ∑ n ∈ range K.parts.length, (((K.parts.getD n []).getD j default).1 + (((K.parts.getD n []).getD j default).2.map (max 0)).sum) ≤ 128 := by cases K <;> decide
theorem Coding.abs_feature [Dims] (n) {j} (hj : j < K.features) (c) : |K.feature n j c| ≤ 128 :=
  have h := K.coefs j hj; have b (x) (k) := weigh_le (bit_bits x _) (first := 0) ((K.parts.getD k []).getD j default).2 le_rfl
  abs_le.2 ⟨h.2.1.trans (sum_le_sum fun k _ => add_le_add_right (b _ k).1 _), le_trans (sum_le_sum fun k _ => add_le_add_right (b _ k).2 _) h.2.2⟩
theorem features_forced [Dims] (hW : Based D W) (H : Here B a s t e) {key table first} {n : ℕ → ℤ} (z : ∀ e, Ok e → prime ∣ (features B i K key table first).val W e)
    (hb : ∀ c < Dims.width, ∀ k < K.bits, planes W ⟨.cell, i, table⟩ [a, s, t, c] (first + k) = bit (n c) k) :
    ∀ j < K.features, ∀ c < K.columns, W ⟨.cell, i, key⟩ [a, s, t, K.columns * j + c] = K.feature n j c := fun j hj c hc => by
  have z' := K.axes
  have H := (H.update K.axis (i := j) (by omega)).update K.column (i := c) (by omega)
  have z := z _ H.ok
  rw [features, Ex.val_sub, H.sum K.part z'.2.2.1 (f := fun k => Code.feature (K.parts.getD k []) (n (K.columns * k + c)) j) fun k hk H => by
    have q := (K.coefs j hj).1 k hk
    values [Code.rule, Cell.val_form, H.token, val_two, z'.2.1, update_other (u := K.axis) (v := K.part) (by simp), update_other (u := K.axis) (v := K.column) (by simp),
      update_other (u := K.column) (v := K.part) (by simp), ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range, hk, q.1, if_true, Code.feature]
    rw [weigh_congr (b' := bit (n (K.columns * k + c))) (first' := 0) _ fun l m => by rw [hb _ (by nlinarith) l (by omega), zero_add]]] at z
  values [featured, H.token, val_two, z'.2.1, update_other (u := K.axis) (v := K.column) (by simp)] at z
  exact eq_of_small z (hW.small ..) ((Coding.abs_feature n hj c).trans (by norm_num))
theorem val_line [Dims] (H : Here B a s t e) {i' name key} {us : List Var} (ho : ∀ v ∈ us, 8 < v.name) {n : ℕ → ℤ}
    (h : ∀ j < K.features, ∀ c < K.columns, W ⟨.cell, i', name⟩ [a, s, t, K.columns * j + c] = K.feature n j c) :
    (onFeatures i K (featured B i' K name) key us).val W e = line K n fun k => W.weights i key (us.map e ++ k) :=
  H.sum _ K.axes.1 fun j hj H => H.sum _ K.axes.2.1 fun c hc H => by
    values [List.foldr_nil, featured, H.token, val_two, K.axes.2.1, update_other (u := K.axis) (v := K.column) (by simp), h j hj c hc]
    rw [map_update fun v m => by have := ho v m; simp; omega, map_update fun v m => by have := ho v m; simp; omega]
theorem val_dot [Dims] (H : Here B a s t e) {name key} {us : List Var} (ho : ∀ v ∈ us, 8 < v.name) {n : ℕ → ℤ} (hn : ∀ c < Dims.width, 0 ≤ n c ∧ n c < 2 ^ 14) (hK : K = .split)
    (h : ∀ j < K.features, ∀ c < K.columns, W ⟨.cell, i, name⟩ [a, s, t, K.columns * j + c] = K.feature n j c) :
    ((featured B i K name * (is K.axis 0 + 128 * is K.axis 1) * weight i key (each (us ++ [K.column]))).sums [K.axis, K.column]).val W e = dot (n · - 2 ^ 13) fun k => W.weights i key (us.map e ++ k) := by
  refine (H.sum (f := fun j => ∑ c ∈ range K.columns, K.feature n j c * ((if j = 0 then 1 else 0) + 128 * if j = 1 then 1 else 0) * W.weights i key (us.map e ++ [c])) _ K.axes.1 fun j hj H => H.sum _ K.axes.2.1 fun c hc H => ?_).trans ?_
  · values [List.foldr_nil, featured, H.token, val_two, K.axes.2.1, update_other (u := K.axis) (v := K.column) (by simp), h j hj c hc]
    rw [map_update fun v m => by have := ho v m; simp; omega, map_update fun v m => by have := ho v m; simp; omega]
  subst hK
  rw [sum_comm]
  refine sum_congr rfl fun c m => ?_
  have := hn c (mem_range.1 m)
  rw [← sum_mul]; congr 1
  simp [Coding.features, Coding.feature, Coding.parts, Code.feature, weigh, bit, sum_range_succ]; omega
theorem abs_line [Dims] (n) {w} (h : ∀ j < K.features, ∀ c < K.columns, |w [j, c]| ≤ 128) : |line K n w| ≤ Dims.most := have := K.axes
  (abs_sum_le (A := Dims.width * (128 * 128)) fun j m => (abs_sum_le fun c m' => abs_mul_le (Coding.abs_feature _ m c) (h j m c m')).trans (by omega)).trans
    ((mul_le_mul_of_nonneg_right (c := 3) (by omega) (by omega)).trans_eq (by unfold Dims.most; ring))

/-! ## The format -/
theorem within_le {x : Array ℤ} {A} (h : within x A) (k) (hA : 0 ≤ A := by norm_num) : |x.getD k 0| ≤ A := by
  rw [Array.getD]; split
  exacts [of_decide_eq_true (Array.all_eq_true.1 h k ‹_›), hA]
theorem Settings.block_ok (ok : S.ok) (hi : i < S.layers.size) : (S.block (i + 1)).ok S := by
  rw [Settings.block, Nat.add_sub_cancel, Array.getD, dif_pos hi]; exact Array.all_eq_true.1 (of_decide_eq_true ok).2.2.2.2.2.1 i hi
theorem Settings.outer_ok (ok : S.ok) (hi : i ≤ S.layers.size) : (S.outer i).ok (S.code.bits + 3) := by
  cases i; exacts [(of_decide_eq_true ok).2.2.2.2.1, (of_decide_eq_true (S.block_ok ok hi)).2.1.2.1]
theorem ranged_ok {key axes bits} (h : (axes.map (·.name)).Nodup ∧ 26 ∉ axes.map (·.name)) (hb : bits ≤ 23) : (ranged key axes bits).ok := by
  have := two_pow_le (n := bits - 1) (m := 22) (by omega); have := two_pow_pos (bits - 1)
  exact decide_eq_true ⟨.of_map _ h.1, fun v m q => h.2 (q ▸ List.mem_map_of_mem m), by simp only [ranged]; split <;> omega, by simp only [ranged, abs_le]; omega⟩
theorem ranged_abs {key axes bits l} (h : (ranged key axes bits).Holds w) (hl : List.Forall₂ (· ≤ ·) l (tops axes)) : |w key l| ≤ 2 ^ (bits - 1) := h.abs hl (by simp [ranged])
theorem halves_is [Dims] {q} (m : q ∈ L.halves) : q.2.2 = [] ∨ q.2.2 = [expert] := by
  simp only [Block.halves, List.mem_cons, List.mem_map] at m; rcases m with rfl | ⟨_, -, rfl⟩ <;> simp
theorem ranges_ok (ok : (S.block i).ok S) : ∀ r ∈ ranges S i, r.ok := by
  have o := of_decide_eq_true ok
  simp only [ranges, Half.ranges, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap]
  refine ⟨⟨by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> (try split_ifs) <;> exact ranged_ok (by simp) (by omega), fun R m => ranged_ok (by simp) ?_⟩, fun q m => ?_⟩
  · have := of_decide_eq_true (o.2.1.2.2.2 R (by simpa using m)); omega
  · have := of_decide_eq_true (o.2.2.1 q m)
    refine ⟨?_, ?_, ?_, nofun⟩ <;> (try split_ifs) <;> exact ranged_ok (by rcases halves_is m with h | h <;> simp [h]) (by omega)
def Short.Holds [Dims] (q : Short) (w : Layer) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (tops q.lines) → ∑ c ∈ range Dims.width, w q.key (l ++ [c]) ^ 2 ≤ q.cap
theorem Short.squares [Dims] {q : Short} {rs} (ok : q.ok rs) : let w := weight i q.key (each (q.lines ++ [channel])); (Ex.sum channel (w * w)).val W e = ∑ c ∈ range Dims.width, W.weights i q.key (q.lines.map e ++ [c]) ^ 2 := by
  values [Ex.val_sum, map_update (v := channel) fun v m => ((of_decide_eq_true ok).1.2 v m).2, sq, channel_size]
theorem Short.holds [Dims] {q : Short} {rs} (ok : q.ok rs) (h : (q.rules i).Hold W) (R : ∀ r ∈ rs, r.Holds (W.weights i)) : q.Holds (W.weights i) := fun l hl => by
  obtain ⟨o, c, r, m, k, a, b⟩ := of_decide_eq_true ok
  obtain ⟨e, he, rfl⟩ := exists_env o.1 hl
  have y (c) (hc : c < Dims.width) : |W.weights i q.key (q.lines.map e ++ [c])| ≤ 1024 := k ▸ (R r m).abs (a ▸ List.rel_append hl (by simp; omega)) b
  have b := abs_le.1 (abs_sum_le fun c m => abs_mul_le (y c m) (y c m)); have := pow_le_pow_right₀ (a := (128 : ℤ)) (by omega) c.2.2; have := Dims.sizes.1
  have := room_nonneg h (fun v m => (o.2 v m).1) c.2.2 he
  simp only [Ex.val_sub, squares ok, Ex.val_num, sq, abs_le] at this ⊢
  omega
theorem Half.limit_le (H : Half) {sum} (h : sum ≤ 2 ^ 28) (key) : H.limit sum key ≤ 2 ^ 28 := by unfold limit; split <;> omega
theorem Half.limit_up (H : Half) (sum) : (H.limit sum "up" : ℤ) ≤ sum := by simp [limit]
/-- The lines of gate and up. -/
def Block.Short (L : Block) (S : Settings) (H : Half) (key : String) (y : List ℕ → ℤ) : Prop := if H.narrow then ∑ c ∈ range Dims.width, y [c] ^ 2 ≤ L.inner.cap (H.limit (S.bound H) key) (L.code.bits - 9) else
  Capped L.code.gauge L.code.columns (L.code.cap L.inner (H.limit (S.bound H) key)) y
/-- What soundness needs of a half's weights. -/
structure Half.Facts [Dims] (H : Half) (P : String → (List ℕ → ℤ) → Prop) (w : Layer) (name : String) (under : List ℕ) : Prop where
  short : ∀ key ∈ ["gate", "up"], ∀ g < H.groups.size, ∀ j < 128, P key fun k => w (name ++ key) (under ++ g :: j :: k)
  down : ∀ c < Dims.width, ∀ g < H.groups.size, ∀ j < 128, |w (name ++ "down") (under ++ [c, g, j])| ≤ 2 ^ (H.bits - 1)
structure Facts (S : Settings) (L : Block) (w : Layer) : Prop where
  q : ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, ∀ f < S.code.features, ∀ d < S.code.columns, |w "q" [g, h, p, c, f, d]| ≤ 128
  kv : ∀ key ∈ ["k", "v"], ∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, |w ("first_" ++ key) [h, p, c]| ≤ 2 ^ 22 ∧ (key = "k" ∨ L.v.finer = 0 → ∀ f < S.code.features, ∀ d < S.code.columns, |w key [h, p, c, f, d]| ≤ 128)
  v : L.v.finer ≠ 0 → ∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, ∀ d < Dims.width, |w "v" [h, p, c, d]| ≤ 2 ^ 10
  o : ∀ d < Dims.width, ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, |w "o" [d, g, h, p, c]| ≤ 2 ^ (L.bits - 1)
  router : ∀ R ∈ L.router, ∀ e < Dims.experts, ∀ d < Dims.width, |w "router" [e, d]| ≤ 2 ^ (R.weightBits - 1)
  halves : ∀ q ∈ L.halves, ∀ l, List.Forall₂ (· ≤ ·) l (tops q.2.2) → q.1.Facts (L.Short S q.1) w q.2.1 l
theorem Coding.cap_nonneg [Dims] (N x) : 0 ≤ K.cap N x := Int.ediv_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) K.off_nonneg))
theorem cap_ok [Dims] {key lines cap} (h : (lines.map (·.name)).Nodup ∧ ∀ v ∈ lines, v.name ≠ 26 ∧ v.name ≠ 6 ∧ v.name ≠ 34) (c : 0 ≤ cap ∧ cap < 128 ^ 6) : Cap.ok ⟨key, lines, K.gauge, K.column, cap⟩ :=
  decide_eq_true (by refine ⟨.of_map _ h.1, h.2, rfl, show K.column.top < _ by have := K.axes; have := Dims.sizes.1; omega, ?_, ?_, ?_, c⟩ <;> dsimp only <;> cases K <;> decide)
theorem once_iff : (once S).Hold W ↔ (Rules.all (bounding S)).Hold W ∧ ∀ i < S.layers.size + 1, ∀ q ∈ strays S i, (q.rules i).Hold W := by
  have all {l} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, .all⟩
  simp only [once, bounding, onceAt, all, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range, Nat.forall_lt_succ_left', List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, fun i m => ⟨⟨(c i m).1, (c i m).2.2.1⟩, (c i m).2.2.2⟩⟩, b, fun i m => (c i (by omega)).2.1⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨a, b, fun i m => ⟨(c i m).1.1, d i (by omega), (c i m).1.2, (c i m).2⟩⟩⟩
theorem once_at (h : (once S).Hold W) (hi : i < S.layers.size) : (onceAt S (i + 1)).Hold W := ((once_iff.1 h).1.of_all (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))).of_all (.head _)
theorem ranges_hold (ok : (S.block i).ok S) (hW : Based D W) (h : (onceAt S i).Hold W) : ∀ r ∈ ranges S i, r.Holds (W.weights i) := fun r m =>
  Range.holds (ranges_ok ok r m) hW (h.of_all (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem m))))
theorem shorts_hold {T} (ok : S.ok) (h : (body S).Format T) (hi : i < S.layers.size) : ∀ q ∈ shorts S (i + 1), q.Holds (T (i + 1)) := fun q m => by
  obtain ⟨W, hW, rfl, h⟩ := h
  exact Short.holds ((of_decide_eq_true ok).2.2.2.2.2.2 i hi |>.1 q m) ((once_at h hi).of_all (List.mem_append_right _ (.tail _ (.tail _ (List.mem_map_of_mem m))))) (ranges_hold (S.block_ok ok hi) hW (once_at h hi))
theorem facts_at (ok : (S.block (i + 1)).ok S) (hW : Based D W) (h : (onceAt S (i + 1)).Hold W) (sh : ∀ q ∈ shorts S (i + 1), q.Holds (W.weights (i + 1))) : Facts S (S.block (i + 1)) (W.weights (i + 1)) := by
  have R := ranges_hold ok hW h
  have r := R
  simp only [ranges, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap] at r
  obtain ⟨⟨⟨q, k, v, k', v', o, -⟩, r⟩, u⟩ := r
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => ranged_abs q (by simp; omega), ?_, fun f _ _ _ _ _ _ _ _ => ranged_abs (if_neg f ▸ v :) (by simp; omega), fun _ _ _ _ _ _ _ _ _ _ => ranged_abs o (by simp; omega),
    fun R m _ _ _ _ => ranged_abs (r R (by simpa using m)) (by simp; omega), fun q m l hl => ?_⟩
  · simp only [List.forall_mem_cons, String.reduceAppend]
    exact ⟨fun _ _ _ _ _ _ => ⟨ranged_abs k' (by simp; omega), fun _ _ _ _ _ => ranged_abs k (by simp; omega)⟩, fun _ _ _ _ _ _ => ⟨ranged_abs v' (by simp; omega), fun f _ _ _ _ => ranged_abs (if_pos (f.resolve_left (by decide)) ▸ v :) (by simp; omega)⟩, nofun⟩
  have app {k : List ℕ} {vs} (m : List.Forall₂ (· ≤ ·) k (tops vs)) : List.Forall₂ (· ≤ ·) (l ++ k) (tops (q.2.2 ++ vs)) := by rw [tops, List.map_append]; exact List.rel_append hl m
  refine ⟨fun key x g _ j _ => ?_, fun _ _ _ _ _ _ => ranged_abs (u q m _ (.head _)) (app (by simp; omega))⟩
  have z := (S.block (i + 1)).code.axes
  rw [Block.Short]; split_ifs with n
  · simpa only [List.append_assoc, List.cons_append, List.nil_append] using sh _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, m, List.mem_ite_nil_right.2 ⟨n, List.mem_map_of_mem x⟩⟩)) _ (app (k := [g, j]) (by simp; omega))
  have := Cap.holds (cap_ok (by rcases halves_is m with h | h <;> simp [h]) ⟨Coding.cap_nonneg .., ((of_decide_eq_true (of_decide_eq_true ok).2.1.2.2.1).2 q m).2 n key x⟩) hW
    (h.of_all (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, m, List.mem_ite_nil_left.2 ⟨n, List.mem_map_of_mem x⟩⟩))))))
    (Cap.bytes (decide_eq_true ⟨_, .tail _ (List.mem_map_of_mem x), rfl, by simp [n, ranged, tops, z.2.2.2.2.2.2.2.2], by simp [ranged]⟩) (u q m)) _ (app (k := [g, j]) (by simp; omega))
  simpa only [z.2.1, List.append_assoc, List.cons_append, List.nil_append] using this
theorem facts {T} (ok : S.ok) (h : (body S).Format T) (hi : i < S.layers.size) : Facts S (S.block (i + 1)) (T (i + 1)) :=
  have sh := shorts_hold ok h hi; let ⟨_, hW, e, h⟩ := h; e ▸ facts_at (S.block_ok ok hi) hW (once_at h hi) (e ▸ sh)

variable (ok : S.ok) (F : Facts S L w) (X : ℕ → Row) {g h p c : ℕ}
include F in
theorem Facts.sums (t) (hg : g < Dims.queries) (hh : h < Dims.heads) (hp : p < 2) (hc : c < 64) : |sums S w X "q" t [g, h, p, c]| ≤ Dims.most := abs_line _ (F.q g hg h hh p hp c hc)
include F in
theorem Facts.opened (t) {key} (m : key ∈ ["k", "v"]) (f : key = "k" ∨ L.v.finer = 0) (hh : h < Dims.heads) (hp : p < 2) (hc : c < 64) : |opened S w X key t [h, p, c]| ≤ Dims.most := by
  unfold Ten.opened; split_ifs
  exacts [(F.kv key m h hh p hp c hc).1.trans Dims.most_le.1, abs_line _ ((F.kv key m h hh p hp c hc).2 f)]
include F in
theorem Facts.value (o : L.ok S) (t) (hx : ∀ c < Dims.width, |halfSteps (S.code.bits + 3) L.before ((X t).code c)| ≤ 2 ^ 14 + 7) (hh : h < Dims.heads) (hp : p < 2) (hc : c < 64) : |valueSum S L w X t [h, p, c]| ≤ 2 ^ 40 := by
  unfold valueSum; split_ifs with f
  exacts [(F.opened X t (by simp) (.inr f) hh hp hc).trans (Dims.most_le.2.trans (by norm_num)), (abs_mul_le ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (of_decide_eq_true (of_decide_eq_true o).2.1.2.2.1).1.1))
    (F.kv "v" (by simp) h hh p hp c hc).1).trans (by norm_num), (abs_sum_le fun d m => abs_mul_le (hx d m) (F.v f h hh p hp c hc d m)).trans (by have := Dims.sizes.1; omega)]
include ok
theorem abs_rotated {Q : Heads} (o : Q.ok) {y k} (hp : p < 2) (hy : ∀ p < 2, |y p| ≤ Dims.most) : |Q.scale.getD k 0 * rotated S L t y p c| ≤ 2 ^ 63 ∧ |round (Q.scale.getD k 0 * rotated S L t y p c) Q.shift| ≤ 2 ^ 54 + 1 := by
  have ok := of_decide_eq_true ok; have o := of_decide_eq_true o; have := Dims.most_le
  have : |Q.scale.getD k 0 * rotated S L t y p c| ≤ 2 ^ 20 * (2 ^ 13 * Dims.most + 2 ^ 13 * Dims.most) := abs_mul_le (within_le o.1 k) (by
    rw [rotated]; split
    exacts [abs_add_le' (abs_mul_le (within_le ok.2.2.1 _) (hy p hp)) (abs_mul_le (within_le ok.2.2.2.1 _) (by split_ifs <;> (try rw [abs_neg]) <;> apply hy <;> omega)), (hy p hp).trans (by omega)])
  exact ⟨this.trans (by omega), abs_round (by have := o.2.2.2; rw [pow_add] at this; omega)⟩
include F in
theorem Facts.score (o : L.ok S) (t r) (hg : g < Dims.queries) (hh : h < Dims.heads) : |score S L w X t g h r| ≤ 2 ^ 126 := have o := (of_decide_eq_true o).1
  (abs_mul_le o.2.2.1 (abs_sum_le fun _ hp => abs_sum_le fun _ hc => abs_mul_le (abs_rotated ok o.1 hp fun _ m => F.sums X t hg hh m hc).2
    (abs_rotated ok o.2.1 hp fun _ m => F.opened X r (by simp) (.inl rfl) hh m hc).2)).trans (by norm_num)
end KL.Ten
