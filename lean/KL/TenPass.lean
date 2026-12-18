-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenPass.lean: what passes the one-time proof has short lines, heads within their reach and logits within their bound. After KL/IntsBoundsOk. -/
import KL.TenSpread
import KL.LlamaValid
namespace KL.Ten
open Finset Function Spec Ints
open Nemotron (each vals_each update_other Axis.limb)
open Llama (pA cA headSquares)
variable {W : World} {e : Env} {i : ℕ} {S : Settings} {K : Coding} {Q : Heads} {key : String} {hs : List Var} {often L : ℤ} {w : Tensors}

def Heads.sizes [Dims] (Q : Heads) (i : ℕ) (key : String) (hs : List Var) (K : Coding) : List (Nm × List ℕ × ℕ) := [(⟨.data, 0, "head/eye"⟩, [1, 63, 1, 63], 1),
  (⟨.data, i, key ++ "/scale"⟩, tops (hs ++ [pA, cA]), 2 ^ 20), (⟨.data, i, key ++ "/reach"⟩, tops hs, 2 ^ 82 + 128 * 2 ^ (Q.bits + 4)), (⟨.weight, i, "first_k"⟩, [hA.top, 1, 63], 2 ^ 22),
  (⟨.cell, i, key ++ "/ints_gauge"⟩, tops (hs ++ [pA, cA]) ++ [K.features - 1, K.columns - 1], 960 * 128), (⟨.cell, i, key ++ "/root"⟩, tops (Axis.limb Q.limbs :: (hs ++ [pA, cA, pB, cB])), 127)]
def Heads.passes [Dims] (Q : Heads) (i : ℕ) (key : String) (hs : List Var) (K : Coding) (often : ℤ) : Bool :=
  Q.reach.size ≠ 0 ∧ within Q.reach (2 ^ 41) ∧ ∀ q ∈ Q.rooms i key hs K often, q.tame ((Q.sizes i key hs K).lookup ·)
def strayKeys : List String := ["q", "k", "v", "gate", "up", "routed_gate", "routed_up", "head/lines"].flatMap fun k => [k ++ "/stray0", k ++ "/stray1"]
def onceKeys : List String := strayKeys ++ ["q", "k", "v", "gate", "up", "routed_gate", "routed_up", "head/lines"].flatMap (fun k => [k ++ "/ints_gauge", k ++ "/limbs0"]) ++
  ["first_k/limbs0", "first_k/limbs1", "first_v/limbs0", "first_v/limbs1", "q/root", "q/under", "q/over", "k/root", "k/under", "k/over", "o/limbs0", "down/limbs0", "routed_down/limbs0"] ++
  ["gate", "up", "routed_gate", "routed_up"].flatMap fun k => [k ++ "/ints_gram", k ++ "/limbs1"]
def Settings.passes (S : Settings) : Bool := (once S).reads onceKeys (onceData S) ∧ S.headCap < 128 ^ 6 ∧ ∀ j < S.layers.size, let i := j + 1
  ((S.block i).q.passes i "q" [gA, hA] S.code (S.often i) ∧ (S.block i).k.passes i "k" [hA] S.code (S.often i) ∧ (∀ q ∈ columns S i, q.ok) ∧ ∀ q ∈ spreads S i, q.ok) ∧ (∀ q ∈ caps S i, q.ok ∧ q.among (ranges S i)) ∧
  0 < S.often i ∧ (S.outer j).reach ^ 2 + S.code.columns * S.code.off ≤ S.often i * (2 ^ (S.code.bits - 1)) ^ 2

theorem once_fill (p : S.passes) (h : (body S).Format w) : Fills (Keyed onceKeys) fun W => Based (onceData S) W → W.weights = w → (once S).Hold W := Rules.Passes.fills h (of_decide_eq_true p).1
theorem cap_rules (h : (onceAt S i).Hold W) {q} (m : q ∈ caps S i) : (q.rules i).Hold W := h.of_all (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m)))
theorem caps_hold (ok : S.ok) (p : S.passes) (h : (body S).Format w) (h0 : 0 < i) (hi : i ≤ S.layers.size) : ∀ q ∈ caps S i, q.Holds (w i) := fun q m => by
  obtain ⟨W, hW, rfl, h⟩ := h; obtain _ | i := i; · omega
  have c := ((of_decide_eq_true p).2.2 i hi).2.1 q m
  exact Cap.holds c.1 hW (cap_rules (once_at h hi) m) (Cap.bytes c.2 (ranges_hold (S.block_ok ok hi) hW (once_at h hi)))
/-- y are a head's lines under the gauge, f its first sums, and s its scales. -/
theorem reach_root {y : ℕ → ℕ → ℕ → ℤ} {f s : ℕ → ℤ} {root : ℕ → ℕ → ℤ} {r E : ℤ} {rows width n N : ℕ} (hN : N ≤ 128) (h : ∀ i < N, ∀ j < N, |(r ^ 2 - 128 * E) * (if i = j then 1 else 0) -
    s i * s j * (n * ∑ a ∈ range rows, ∑ k ∈ range width, y i a k * y j a k + f i * f j) - ∑ k ∈ range N, root i k * root j k| ≤ E) :
    ∑ i ∈ range N, (s i * f i) ^ 2 ≤ r ^ 2 ∧ ∀ m : ℕ → ℕ → ℤ, 0 < n → n * ∑ i ∈ range N, (s i * ∑ a ∈ range rows, ∑ k ∈ range width, m a k * y i a k) ^ 2 ≤ r ^ 2 * ∑ a ∈ range rows, ∑ k ∈ range width, m a k ^ 2 := by
  have s := stretch (n := N) (most := r ^ 2) (root := root) (s := insertNone (range n ×ˢ range rows ×ˢ range width)) (Y := fun i k => s i * k.elim (f i) fun q => y i q.2.1 q.2.2)
    (gram := fun i j => s i * s j * (n * ∑ a ∈ range rows, ∑ k ∈ range width, y i a k * y j a k + f i * f j)) (decide_eq_true fun i hi => by
      have := abs_le.1 (h i hi i hi)
      refine (sum_le_sum (g := fun j => if j = i then 0 else E) fun j m => ?_).trans ?_
      · split_ifs with q; · rfl
        simpa [Ne.symm q] using h i hi j (mem_range.1 m)
      · rw [← add_sum_erase _ _ (mem_range.2 hi), if_pos rfl, sum_congr rfl fun j m => if_neg (ne_of_mem_erase m), sum_const, card_erase_of_mem (mem_range.2 hi)]
        simp only [if_true, card_range, nsmul_eq_mul] at this ⊢; nlinarith [show ((N - 1 : ℕ) : ℤ) ≤ 127 by omega]) (fun i _ j _ => by
      simp only [sum_insertNone, Option.elim, sum_product, sum_const, card_range, nsmul_eq_mul, mul_mul_mul_comm (s i), ← mul_sum]; ring) (sq_nonneg r)
  refine ⟨by simpa [sum_insertNone] using s fun k => k.elim 1 0, fun m hn => ?_⟩
  have := s fun k => k.elim 0 fun q => m q.2.1 q.2.2
  simp only [sum_insertNone, Option.elim, sum_product, sum_const, card_range, nsmul_eq_mul, mul_left_comm _ (‹ℕ → ℤ› _), ← mul_sum, mul_pow, zero_mul, zero_add] at this ⊢
  simp only [mul_left_comm _ ((n : ℤ) ^ 2), ← mul_sum] at this
  exact le_of_mul_le_mul_left (by linarith) (Int.natCast_pos.2 hn)
theorem Heads.keeps [Dims] (o : Q.ok) (p : Q.passes i key hs K often) (hh : hs = [gA, hA] ∨ hs = [hA]) (hW : Based (boundData.tail ++ Q.data i key hs) W) (h : (Q.rules i key hs K often).Hold W)
    (f : (ranged "first_k" [hA, pA, cA] 23).Holds (W.weights i)) (y : ∀ l, List.Forall₂ (· ≤ ·) l (tops (hs ++ [pA, cA])) → ∀ a < K.features, ∀ c < K.columns,
      W ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c]) = gauged K.gauge (fun k => W.weights i key (l ++ k)) a c ∧ |W ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c])| ≤ 960 * 128)
    (hL : 0 < often ∧ L ^ 2 + K.columns * K.off ≤ often * (2 ^ (K.bits - 1)) ^ 2) (he : Ok e) :
    let w := W.weights i; let x := KL.flat (tops hs) (hs.map e); let s c := Q.scale.getD (64 * x + c) 0; let r := Q.reach.getD x 0
    (key = "k" → headSquares s (fun a b => w ("first_" ++ key) (hs.map e ++ [a, b])) ≤ r ^ 2) ∧ ∀ n, Input K L n → headSquares s (fun a b => line K n fun k => w key (hs.map e ++ [a, b] ++ k)) ≤ r ^ 2 := by
  intro w x s r
  obtain ⟨p0, p1, p⟩ := of_decide_eq_true p
  have z := K.axes
  rw [Heads.rules, if_neg p0] at h
  have d := hW.data
  simp only [boundData, Heads.data, List.tail_cons, List.cons_append, List.nil_append, List.forall_mem_cons] at d
  have known : Known.Holds ((Q.sizes i key hs K).lookup ·) W := fun n q m l hl => by
    have m : (n, q) ∈ Q.sizes i key hs K := by obtain ⟨a, b, c, -⟩ := List.lookup_eq_some_iff.1 m; simp [c]
    simp only [Heads.sizes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [d.1 l hl]; split <;> simp
    · rw [d.2.1 l hl]; exact within_le (of_decide_eq_true o).1 _
    · have := within_le p1 (KL.flat (tops hs) l); have := abs_le.1 (abs_mul_le this this); have := two_pow_pos (Q.bits + 4)
      rw [d.2.2.1 l hl, sq, abs_le]; push_cast; omega
    · exact ranged_abs f hl
    · obtain ⟨u, v, rfl, hu, hv⟩ : ∃ u v, l = u ++ v ∧ List.Forall₂ (· ≤ ·) u (tops (hs ++ [pA, cA])) ∧ List.Forall₂ (· ≤ ·) v [K.features - 1, K.columns - 1] :=
        ⟨_, _, (List.take_append_drop _ l).symm, List.forall₂_take_append _ _ _ hl, List.forall₂_drop_append _ _ _ hl⟩
      match v, hv with | [a, c], .cons _ (.cons _ .nil) => exact (y u hu a (by omega) c (by omega)).2
    · obtain ⟨e, he, rfl⟩ := exists_env (List.Nodup.of_map (·.name) (by rcases hh with rfl | rfl <;> simp)) hl
      have := (h.of_all (.head _) e he).within _ (.head _)
      simp only [vals_each] at this; rw [abs_le]; omega
  have room (q) (m) {e} (he : Ok e) := Room.nonneg known (p q m) (h.of_all (.tail _ (List.mem_map_of_mem m))) he
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hL.1.le
  have at2 {a} (ha : a < 128) : List.Forall₂ (· ≤ ·) (hs.map e ++ [a / 64, a % 64]) (tops (hs ++ [pA, cA])) := by rw [tops, List.map_append]; exact List.rel_append (Ok.tops he _) (by simp; omega)
  have key := reach_root (rows := K.features) (width := K.columns) (n := n) (r := r) (E := 2 ^ (Q.bits + 4)) (s := fun x => s (x % 64)) (f := fun x => if key = "k" then w ("first_" ++ key) (hs.map e ++ [x / 64, x % 64]) else 0)
    (y := fun x j k => gauged K.gauge (fun l => w key (hs.map e ++ [x / 64, x % 64] ++ l)) j k)
    (root := fun x k => ∑ j ∈ range Q.limbs, 128 ^ j * W ⟨.cell, i, key ++ "/root"⟩ (j :: (hs.map e ++ [x / 64, x % 64, k / 64, k % 64])) - 2 ^ Q.bits) le_rfl fun a ha b hb => by
      have E := (((he.update (v := pA) (i := a / 64) (by simp; omega)).update (v := cA) (i := a % 64) (by simp; omega)).update (v := pB) (i := b / 64) (by simp; omega)).update (v := cB) (i := b % 64) (by simp; omega)
      have u := room _ (.head _) E; have v := room _ (.tail _ (.head _)) E
      have eye : _ = if a / 64 = b / 64 ∧ a % 64 = b % 64 then (1 : ℤ) else 0 := d.1 [a / 64, a % 64, b / 64, b % 64] (by simp; omega)
      have sc {a} (ha : a < 128) : W ⟨.data, i, key ++ "/scale"⟩ (hs.map e ++ [a / 64, a % 64]) = s (a % 64) := (d.2.1 _ (at2 ha)).trans (by rcases hh with rfl | rfl <;> rfl)
      rw [sum_congr (s₁ := range K.features) rfl fun j m => sum_congr rfl fun k m' => by rw [← (y _ (at2 ha) j (mem_range.1 m) k (mem_range.1 m')).1, ← (y _ (at2 hb) j (mem_range.1 m) k (mem_range.1 m')).1],
        halves_sum fun x z => (∑ j ∈ range Q.limbs, 128 ^ j * W _ (j :: (hs.map e ++ [a / 64, a % 64, x, z])) - 2 ^ Q.bits) * (∑ j ∈ range Q.limbs, 128 ^ j * W _ (j :: (hs.map e ++ [b / 64, b % 64, x, z])) - 2 ^ Q.bits),
        if_congr (show a = b ↔ a / 64 = b / 64 ∧ a % 64 = b % 64 by omega) rfl rfl, ← show _ = r ^ 2 - _ from d.2.2.1 _ (Ok.tops he hs), ← sc ha, ← sc hb, ← eye, abs_le]
      have z1 : K.features - 1 + 1 = K.features := z.1; have z2 : K.columns - 1 + 1 = K.columns := z.2.1
      by_cases f : key = "k" <;> rcases hh with rfl | rfl <;> simp [atMost, rest, root, datum, f, z1, z2, w] at u v ⊢ <;> constructor <;> linarith
  refine ⟨fun f => ?_, fun c hc => ?_⟩
  · rw [headSquares, ← halves_sum]; simpa only [if_pos f] using key.1
  obtain ⟨m, g, M⟩ := hc.gauges
  have t := key.2 m (by omega)
  simp only [← g, mul_left_comm (s _), mul_pow _ (s _ * _), ← mul_sum] at t
  rw [headSquares, ← halves_sum fun a b => (s b * line K c fun k => w _ (hs.map e ++ [a, b] ++ k)) ^ 2]
  have := mul_le_mul_of_nonneg_left (M.trans (mul_le_mul_of_nonneg_left hL.2 (by norm_num))) (sq_nonneg r)
  exact le_of_mul_le_mul_left (a := (n : ℤ) * (64 * 2 ^ (K.bits - 1)) ^ 2) (by nlinarith) (mul_pos hL.1 (by positivity))
/-- **The heads keep their reach.** -/
theorem reach (ok : S.ok) (p : S.passes) (F : (body S).Format w) (h0 : 0 < i) (hi : i ≤ S.layers.size) {g h} (hg : g < Dims.queries) (hh : h < Dims.heads) :
    let L := S.block i; let rq := L.q.reach.getD (Dims.heads * g + h) 0; let rk := L.k.reach.getD h 0
    headSquares (fun c => L.k.scale.getD (64 * h + c) 0) (fun p c => w i "first_k" [h, p, c]) ≤ rk ^ 2 ∧ ∀ n, Input S.code (S.outer (i - 1)).reach n →
      headSquares (fun c => L.q.scale.getD (64 * (Dims.heads * g + h) + c) 0) (fun p c => line S.code n fun k => w i "q" ([g, h, p, c] ++ k)) ≤ rq ^ 2 ∧
      headSquares (fun c => L.k.scale.getD (64 * h + c) 0) (fun p c => line S.code n fun k => w i "k" ([h, p, c] ++ k)) ≤ rk ^ 2 := by
  obtain ⟨W, hW, rfl, H⟩ := F; obtain _ | i := i; · omega
  obtain ⟨⟨pq, pk, -⟩, c, t⟩ := (of_decide_eq_true p).2.2 i hi
  have k := S.block_ok ok hi; have H := once_at H hi; have R := ranges_hold k hW H; have k := (of_decide_eq_true k).1; have z := S.code.axes
  have E := (ok_zero.update (v := gA) (Nat.le_sub_one_of_lt hg)).update (v := hA) (Nat.le_sub_one_of_lt hh)
  have y (q) (m : q ∈ caps S (i + 1)) {l a d} (hl x x') := Cap.stored (c q m).1 hW (cap_rules H m) (Cap.bytes (c q m).2 R) (l := l) hl (a := a) (c := d) x x'
  have d {D} (m : D ⊆ _) : Based (boundData.tail ++ D) W := hW.mono (List.append_subset.2 ⟨List.subset_append_left .., fun _ x => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_left _ (m x)⟩)⟩)
  have a := Heads.keeps k.1 pq (.inl rfl) (d (List.subset_append_left ..)) (H.of_all (by simp)) (R _ (by simp [ranges])) (fun _ l _ _ _ _ => y _ (.head _) l (by simp only; omega) (by simp only; omega)) t E
  have b := Heads.keeps k.2.1 pk (.inr rfl) (d (List.subset_append_right ..)) (H.of_all (by simp)) (R _ (by simp [ranges])) (fun _ l _ _ _ _ => y _ (.tail _ (.head _)) l (by simp only; omega) (by simp only; omega)) t E
  simp only [List.map_cons, List.map_nil, update_self, update_other (u := gA) (v := hA) (by simp), show KL.flat (tops [gA, hA]) [g, h] = Dims.heads * g + h by simp [KL.flat, volume, mul_comm, Nat.sub_add_cancel Dims.sizes.2.2.1.1],
    show KL.flat (tops [hA]) [h] = h by simp [KL.flat, volume]] at a b
  exact ⟨b.1 trivial, fun n m => ⟨a.2 n m, b.2 n m⟩⟩
theorem spread_data (hW : Based (onceData S) W) (hi : i < S.layers.size) {q} (m : q ∈ spreads S (i + 1)) : Based (q.data (i + 1)) W :=
  hW.mono fun _ x => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_right _ (List.mem_flatMap.2 ⟨q, m, x⟩)⟩)
theorem spread_cap {q} (m : q ∈ spreads S i) : (⟨q.key, q.under ++ [q.half.axis, Llama.member], q.code.gauge, q.code.column, q.cap⟩ : Cap) ∈ caps S i := by
  obtain ⟨x, a, k⟩ := List.mem_flatMap.1 m; obtain ⟨m, u⟩ := List.mem_filter.1 a; obtain ⟨y, k, e⟩ := List.mem_map.1 k; rw [← e]
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, List.mem_ite_nil_left.2 ⟨(of_decide_eq_true u).1, List.mem_map_of_mem (List.mem_map_of_mem (f := (·.1)) k)⟩⟩)
/-- **Columns keep their lengths, and groups their spreads.** -/
theorem narrow (ok : S.ok) (p : S.passes) (F : (body S).Format w) (hi : i < S.layers.size) : Narrow S (S.block (i + 1)) (w (i + 1)) := by
  have f := facts ok F hi
  obtain ⟨W, hW, rfl, H⟩ := F
  obtain ⟨⟨-, -, pc, ps⟩, c, -⟩ := (of_decide_eq_true p).2.2 i hi
  have N := ((once_iff.1 H).1.of_all (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))).of_all (.tail _ (.head _))
  have k := S.block_ok ok hi; have H := once_at H hi; have R := ranges_hold k hW H; have k := of_decide_eq_true k
  have col (q : Column) (m) (u : q.most ≠ 0) : q.ok ∧ _ := have m : q ∈ columns S (i + 1) := List.mem_filter.2 ⟨m, decide_eq_true u⟩; ⟨pc q m, N.of_all (List.mem_append_left _ (List.mem_map_of_mem m))⟩
  refine ⟨fun g hg h hh p hp j hj => by simpa only [List.nil_append] using Column.holds (col _ (.head _)) .nil (k := [g, h, p, j]) (by simp; omega) k.1.2.2.2.2.2.2 fun c m => f.o c m g hg h hh p hp j hj, fun q m l hl g hg =>
    ⟨fun j hj => Column.holds (col _ (.tail _ (List.mem_map_of_mem m))) hl (k := [g, j]) (by simp; omega) (of_decide_eq_true (k.2.2.1 q m)).2.2.1 fun c x => (f.halves q m l hl).down c x g hg j hj, fun u x v => ?_⟩⟩
  have m : _ ∈ spreads S (i + 1) := List.mem_flatMap.2 ⟨q, List.mem_filter.2 ⟨m, u⟩, List.mem_map_of_mem v⟩
  have a := spread_cap m; have z := (S.block (i + 1)).code.axes
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using! Spread.holds (ps _ m) (spread_data hW hi m) (N.of_all (List.mem_append_right _ (List.mem_map_of_mem m))) hl (g := g) (by simp; omega) fun j _ _ _ _ _ =>
    Cap.stored (c _ a).1 hW (cap_rules H a) (Cap.bytes (c _ a).2 R) (by rw [tops, List.map_append]; exact List.rel_append hl (by simp; omega)) (by simp only at *; omega) (by simp only at *; omega)
theorem stream_input (ok : S.ok) (hi : i ≤ S.layers.size) (u t) : Input S.code (S.outer i).reach fun c => (stream S w u i t).code c / 8 := by
  have o := S.outer_ok ok hi; have := of_decide_eq_true o
  cases i <;> exact (Norm.lengths o (by omega)).1
theorem head_le (ok : 0 ≤ (S.outer S.layers.size).target) (p : S.headCap < 128 ^ 6) {D} (hW : Based D W) (H : (head S).Hold W) {n} (hn : Input S.code (S.outer S.layers.size).reach n) {v} (hv : v < Dims.lines) :
    |∑ c ∈ range (S.code.features * S.code.columns - 1 + 1), S.code.feature n (c / S.code.columns) (c % S.code.columns) * W.weights 0 "head/lines" [v, c]| ≤ S.logit := by
  have z := S.code.axes; have z' := S.code.sizes
  let V := update W ⟨.weight, 0, "head/lines"⟩ fun l => W.weights 0 "head/lines" [l.getD 0 0, S.code.columns * l.getD 1 0 + l.getD 2 0]
  have c := Cap.holds (W := V) (i := 0) (D := []) (cap_ok (K := S.code) (key := "head/lines") (lines := [word]) (by simp) ⟨Coding.cap_nonneg .., p⟩)
    ⟨fun n l => by by_cases q : n = ⟨.weight, 0, "head/lines"⟩ <;> simp [V, q, World.weights, hW.small], nofun⟩ (.all (by
      simp only [List.forall_mem_cons, z'.1]
      refine ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩, (H.of_all (.tail _ (.head _))).congr rfl fun n m => update_of_ne (by rintro rfl; simp [Rules.names, room, Ex.upTo, Ex.total, List.range_succ, Ex.names, held] at m) .., nofun⟩
      have a : e (gaugeAxis S.code.features) < S.code.features := by have := he (gaugeAxis S.code.features); simp at this; omega
      convert (H.of_all (.head _) e he).zero _ (.head _) using 1
      simp +contextual [V, World.weights, a, -Coding.axis_top, -Coding.column_top, z.1, z.2.1]))
    (fun l hl j _ c _ => by
      obtain ⟨e, he, rfl⟩ := exists_env (by simp) hl
      have := (H.of_all (.head _) _ ((he.update (v := S.code.axis) (i := j) (by simp only at *; omega)).update ‹_›)).within _ (.head _)
      simp [V, World.weights, -Coding.column_top, z.2.1, abs_le] at this ⊢; omega) [v] (by simp; omega)
  have := hn.sum ok (z.2.1 ▸ c) (by omega)
  rw [Nat.sub_add_cancel (Nat.mul_pos z'.2.2.2.1 z'.2.2.1), sum_range_mul]
  refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun j _ => sum_congr rfl fun c m => ?_)) this
  simp [V, World.weights, Nat.mul_add_div z'.2.2.1, Nat.div_eq_of_lt (mem_range.1 m), Nat.mod_eq_of_lt (mem_range.1 m)]
/-- **No logit passes its bound.** -/
theorem logit_le (ok : S.ok) (p : S.passes) (F : (body S).Format w) (u t) {v} (hv : v < Dims.lines) : |∑ c ∈ range ((body S).inputs.top + 1), (body S).out w u t c * w 0 "head/lines" [v, c]| ≤ S.logit :=
  let ⟨_, hW, e, H⟩ := F; e ▸ head_le (of_decide_eq_true (S.outer_ok ok le_rfl)).2.2.2.1 (of_decide_eq_true p).2.1 hW (H.of_all (.head _)) (stream_input ok le_rfl u t) hv
end KL.Ten
