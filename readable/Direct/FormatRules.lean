-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The model's one-time rules (KL/TenBody), without their limbs. -/
import Protocol.Expression
import KL.TenBlank
import KL.Lineup
namespace Readable.Direct.Once
open Finset Function KL KL.Spec KL.Ten
open KL.Ints hiding Heads Norm word
open KL.Nemotron (each Axis.limb)
open KL.Llama (pA cA)
local notation "F" => ZMod Readable.prime
instance : NeZero Readable.prime := ⟨by decide⟩

/-- The element is an integer of this range. -/
def Among (least most : ℤ) (x : F) : Prop := ∃ n : ℤ, least ≤ n ∧ n ≤ most ∧ x = n
/-- It has so many limbs of seven bits. -/
abbrev Spelled (limbs : ℕ) : F → Prop := Among 0 (128 ^ limbs - 1)
theorem cast_eq {a b : ℤ} : (a : F) = b ↔ Spec.prime ∣ a - b := by
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]; rfl
theorem among_small {a b x : ℤ} (s : 2 * |x| < Spec.prime) (ha : -2 ^ 126 ≤ a) (hb : b ≤ 2 ^ 126) : Among a b x ↔ a ≤ x ∧ x ≤ b :=
  ⟨fun ⟨n, p, q, e⟩ => by rw [eq_of_small (cast_eq.1 e) s (abs_le.2 (by omega))]; exact ⟨p, q⟩, fun h => ⟨x, h.1, h.2, rfl⟩⟩
/-- Room on both sides. -/
theorem between_iff {a b : ℤ} {n : ℕ} {x : F} (fits : b - a < 128 ^ n) (le : a ≤ b) (few : n ≤ 17) :
    Spelled n (x - a) ∧ Spelled n (b - x) ↔ Among a b x := by
  have : (128 : ℤ) ^ n ≤ 128 ^ 17 := pow_le_pow_right₀ (by norm_num) few
  refine ⟨fun ⟨⟨u, _, _, p⟩, v, _, _, q⟩ => ⟨a + u, by omega, ?_, by push_cast; linear_combination p⟩, ?_⟩
  · have := zero_of_small (cast_eq.1 (show ((u + v : ℤ) : F) = (b - a : ℤ) by push_cast; linear_combination -p - q))
      (by rw [abs_lt, prime_val]; omega)
    omega
  rintro ⟨k, _, _, rfl⟩
  exact ⟨⟨k - a, by omega, by omega, by simp⟩, b - k, by omega, by omega, by simp⟩
theorem spelled_sum {n} {f : ℕ → ℤ} (h : ∀ k < n, 0 ≤ f k ∧ f k ≤ 127) :
    0 ≤ ∑ k ∈ range n, 128 ^ k * f k ∧ ∑ k ∈ range n, 128 ^ k * f k ≤ 128 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih fun k m => h k (by omega); have := h n (by omega); have : (0 : ℤ) < 128 ^ n := by positivity
    rw [sum_range_succ, pow_succ]; constructor <;> nlinarith

abbrev Inside (l : List ℕ) (vs : List Var) : Prop := List.Forall₂ (· ≤ ·) l (KL.tops vs)
def strayBound [Dims] (K : Coding) (times : ℕ) : ℕ := 4096 * K.columns * (K.bars.headD 0 * times)
/-- A line is short under the gauge, and shorter along its last row. -/
def Short [Dims] (K : Coding) (cap : ℤ) (times : ℕ) (y : ℕ → ℕ → F) : Prop :=
  Spelled 6 (cap - ∑ a ∈ range K.features, ∑ c ∈ range K.columns, y a c * y a c) ∧
  Spelled (((strayBound K times).size + 6) / 7) (strayBound K times - ∑ c ∈ range K.columns, y K.parts.length c * y K.parts.length c)
/-- The matrix of the head number h, whose entries are small: y has the gauged lines, f the first sums. -/
def rest [Dims] (Q : Heads) (K : Coding) (often : ℤ) (h : ℕ) (y : ℕ → ℕ → ℕ → ℕ → F) (f : ℕ → ℕ → F) (root : ℕ → ℕ → ℕ → ℕ → F)
    (p c p' c' : ℕ) : F :=
  Q.room h * (if p = p' ∧ c = c' then 1 else 0) - Q.scale.getD (64 * h + c) 0 * Q.scale.getD (64 * h + c') 0 *
    ((∑ a ∈ range K.features, ∑ k ∈ range K.columns, y p c a k * y p' c' a k) * often + f p c * f p' c') -
    ∑ u ∈ range 2, ∑ v ∈ range 64, (root p c u v - 2 ^ Q.bits) * (root p' c' u v - 2 ^ Q.bits)
def Reaches [Dims] (Q : Heads) (K : Coding) (often : ℤ) (h : ℕ) (y : ℕ → ℕ → ℕ → ℕ → F) (f : ℕ → ℕ → F) : Prop :=
  ∃ root, ∀ p < 2, ∀ c < 64, ∀ p' < 2, ∀ c' < 64, Spelled Q.limbs (root p c p' c') ∧
    Among (-2 ^ (Q.bits + 4)) (2 ^ (Q.bits + 4) - 1) (rest Q K often h y f root p c p' c')
/-- The line at l of a matrix, under the gauge. -/
def seen (S : Settings) (T : Tensors) (K : Coding) (i : ℕ) (key : String) (l : List ℕ) (a c : ℕ) : F :=
  gauged K.gauge (lineAt S T i key l) a c
def first (T : Tensors) (i : ℕ) (key : String) (l : List ℕ) (p c : ℕ) : F := if key = "k" then T i "first_k" (l ++ [p, c]) else 0
def HeadsReach (S : Settings) (T : Tensors) (i : ℕ) (Q : Heads) (key : String) (hs : List Var) : Prop := 0 < Q.reach.size → ∀ l, Inside l hs →
  Reaches Q S.code (S.often i) (KL.flat (KL.tops hs) l) (fun p c => seen S T S.code i key (l ++ [p, c])) (first T i key l)
structure LayerMeant (S : Settings) (T : Tensors) (i : ℕ) : Prop where
  ranges : ∀ r ∈ ranges S i, r.Holds (T i)
  caps : ∀ q ∈ caps S i, ∀ l, Inside l q.lines → Short (codeOf q.gauge) q.cap 1 (seen S T (codeOf q.gauge) i q.key l)
  q : HeadsReach S T i (S.block i).q "q" [gA, hA]
  k : HeadsReach S T i (S.block i).k "k" [hA]
structure Meant (S : Settings) (T : Tensors) : Prop where
  layers : ∀ j < S.layers.size, LayerMeant S T (j + 1)
  bytes : ∀ v < Dims.lines, ∀ c < S.code.features * S.code.columns, -128 ≤ T 0 "head/lines" [v, c] ∧ T 0 "head/lines" [v, c] ≤ 127
  head : ∀ v < Dims.lines, Short S.code S.headCap 4 (seen S T S.code 0 "head/lines" [v])
/-- The settings that the text takes. -/
structure Taken (S : Settings) : Prop where
  none : ∀ j < S.layers.size, shorts S (j + 1) = [] ∧ columns S (j + 1) = [] ∧ spreads S (j + 1) = []
  bars : ∀ j < S.layers.size, ∀ q ∈ caps S (j + 1), (codeOf q.gauge).bars.length = 1
  head : S.code.bars.length = 1
  reach : ∀ j < S.layers.size, ∀ Q ∈ [(S.block (j + 1)).q, (S.block (j + 1)).k], Q.bits ≤ 41 ∧ within Q.reach (2 ^ 41)

variable {W : World} {e : Env} {i n : ℕ} {key : String} {vs : List Var} {K : Coding}
theorem limbs_in {x} (h : ∀ e, Ok e → 0 ≤ W x (vals e (each (Axis.limb n :: vs))) ∧ W x (vals e (each (Axis.limb n :: vs))) ≤ 127)
    (hv : ∀ v ∈ vs, v.name ≠ 26) (he : Ok e) : Spelled n (∑ k ∈ range n, 128 ^ k * W x (k :: vs.map e) : ℤ) := by
  have := spelled_sum (n := n) (f := fun k => W x (k :: vs.map e)) fun k hk => by
    simpa [map_update (v := Axis.limb n) hv] using h _ (he.update (v := Axis.limb n) (i := k) (by simp; omega))
  exact ⟨_, this.1, this.2, rfl⟩
theorem room_has {x a} (h : (room x vs n a).Hold W) (hv : ∀ v ∈ vs, v.name ≠ 26) (he : Ok e) : Spelled n (a.val W e) := by
  rw [cast_eq.2 (by simpa using (h e he).zero _ (.head _))]
  exact limbs_in (fun e he => (h e he).within _ (.head _)) hv he
theorem fill_spelled (key vs n) (f : List ℕ → F) (h : ∀ l, Inside l vs → Spelled n (f l)) :
    Fills (KeyedAt i [key]) fun W => (∀ l, 0 ≤ W ⟨.cell, i, key⟩ l ∧ W ⟨.cell, i, key⟩ l ≤ 127) ∧
      ∀ l, Inside l vs → ∑ k ∈ range n, 128 ^ k * (W ⟨.cell, i, key⟩ (k :: l) : F) = f l := by
  choose! g g0 g1 g2 using h
  refine (Fills.tensor key fun l => g l.tail / 128 ^ l.headD 0 % 128).imp fun W a => ?_
  have a (l) := a l (abs_le.2 (by omega))
  refine ⟨fun l => by rw [a]; omega, fun l m => ?_⟩
  rw [g2 l m, ← Int.emod_eq_of_lt (g0 l m) (Int.lt_of_le_sub_one (g1 l m)), ← sum_limbs]; simp [a]
theorem fill_room' (key vs n) (f : List ℕ → F) (h : ∀ l, Inside l vs → Spelled n (f l)) : Fills (KeyedAt i [key]) fun W =>
    ∀ a : Spec.Ex, (∀ e, Ok e → a.val W e = f (vs.map e)) → (room ⟨.cell, i, key⟩ vs n a).Hold W :=
  (fill_spelled key vs n f h).imp fun _ p _ q e he => ⟨List.forall_mem_singleton.2 (by
    rw [Ex.val_sub, ← cast_eq, q e he, ← p.2 _ (Ok.tops he _)]; simp), nofun, List.forall_mem_singleton.2 (p.1 _)⟩
theorem fill_field (key) (f : List ℕ → F) : Fills (KeyedAt i [key]) fun W => ∀ l, W ⟨.cell, i, key⟩ l = f l :=
  ⟨fun _ l => (f l).valMinAbs, fun _ l => by
    have := ZMod.natAbs_valMinAbs_le (f l); dsimp only; rw [prime_val, Int.abs_eq_natAbs]; generalize Int.natAbs _ = x at *; unfold Readable.prime at this; omega,
    fun W a l => by rw [a _ (by simp [KeyedAt, Keyed])]; simp⟩

section
variable [Dims] {y : List ℕ → ℕ → ℕ → F}
/-- The stored tensor has these values. -/
def Stored (W : World) (i : ℕ) (key : String) (vs : List Var) (K : Coding) (y : List ℕ → ℕ → ℕ → F) : Prop :=
  ∀ l, Inside l vs → ∀ a ∈ range K.features, ∀ c ∈ range K.columns, W ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c]) = y l a c
def capRoom (i : ℕ) (key : String) (vs : List Var) (K : Coding) (cap : ℤ) : Spec.Ex :=
  let y := held i (key ++ "/ints_gauge") (each (vs ++ [gaugeAxis K.features, K.column])); .num cap - (y * y).sums [gaugeAxis K.features, K.column]
variable (st : Stored W i key vs K y) (good : ∀ v ∈ vs, v.name ≠ 26 ∧ v.name ≠ 6 ∧ v.name ≠ 34) (he : Ok e)
include st good he
theorem cap_val (cap) : ((capRoom i key vs K cap).val W e : F) =
    cap - ∑ a ∈ range K.features, ∑ c ∈ range K.columns, y (vs.map e) a c * y (vs.map e) a c := by
  have z1 : K.features - 1 + 1 = K.features := K.axes.1; have z2 : K.columns - 1 + 1 = K.columns := K.axes.2.1
  simp +contextual [-mem_range, capRoom, z1, z2, map_update (v := K.column) fun v m => (good v m).2.1, map_update (v := gaugeAxis _) fun v m => (good v m).2.2,
    st _ (Ok.tops he _)]
theorem stray_one (one : K.bars.length = 1) (times) : ∀ q ∈ strayRooms i key vs K times, (q.a.val W e : F) =
    strayBound K times - ∑ c ∈ range K.columns, y (vs.map e) K.parts.length c * y (vs.map e) K.parts.length c := by
  have z2 : K.columns - 1 + 1 = K.columns := K.axes.2.1
  have row : K.parts.length < K.features := by revert one; cases K <;> decide
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 one
  simp +contextual [-mem_range, strayRooms, strayBound, hb, z2, map_update (v := K.column) fun v m => (good v m).2.1, st _ (Ok.tops he _) _ (mem_range.2 row)]
omit st good he
theorem stray_is (one : K.bars.length = 1) (times) : ∃ a, strayRooms i key vs K times = [⟨key ++ "/stray0", vs, ((strayBound K times).size + 6) / 7, a⟩] := by
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 one
  simp [strayRooms, strayBound, hb]
def shortKeys (key : String) : List String := [key ++ "/ints_gauge", key ++ "/limbs0", key ++ "/stray0"]
def ShortRules (W : World) (i : ℕ) (key : String) (vs : List Var) (K : Coding) (cap : ℤ) (times : ℕ) : Prop :=
  (room ⟨.cell, i, key ++ "/limbs0"⟩ vs 6 (capRoom i key vs K cap)).Hold W ∧ ∀ q ∈ strayRooms i key vs K times, (q.rules i).Hold W
include good
theorem short_fill (one : K.bars.length = 1) {cap times} (h : ∀ l, Inside l vs → Short K cap times (y l)) :
    Fills (KeyedAt i (shortKeys key)) fun W => Stored W i key vs K y ∧ ShortRules W i key vs K cap times := by
  refine ((fill_field _ fun l => y (l.take vs.length) ((l.drop vs.length).getD 0 0) ((l.drop vs.length).getD 1 0)).appendAt
    ((fill_room' _ vs _ _ fun l m => (h l m).1).appendAt (fill_room' _ vs _ _ fun l m => (h l m).2) (by simp)) (by simp)).imp fun W ⟨a, b, c⟩ => ?_
  have st : Stored W i key vs K y := fun l m _ _ _ _ => by
    have : l.length = vs.length := by simpa [KL.tops] using m.length_eq
    rw [a, List.take_left' this, List.drop_left' this]; rfl
  refine ⟨st, b _ fun e he => cap_val st good he _, fun q m => ?_⟩
  have v (e) (he : Ok e) := stray_one st good he one times q m
  obtain ⟨x, k⟩ := stray_is (i := i) (key := key) (vs := vs) one times
  obtain rfl := List.mem_singleton.1 (k ▸ m); exact c _ v
include st in
theorem short_of (one : K.bars.length = 1) (apart : vs.Nodup) {cap times} (h : ShortRules W i key vs K cap times) (l) (m : Inside l vs) :
    Short K cap times (y l) := by
  obtain ⟨e, he, rfl⟩ := exists_env apart m
  obtain ⟨x, k⟩ := stray_is (i := i) (key := key) (vs := vs) one times
  have m := k.symm ▸ List.mem_singleton_self _
  exact ⟨cap_val st good he _ ▸ room_has h.1 (fun v m => (good v m).1) he,
    stray_one st good he one times _ m ▸ room_has (h.2 _ m) (fun v m => (good v m).1) he⟩
omit good

variable {Q : Heads} {often : ℤ} (hh : vs = [gA, hA] ∨ vs = [hA])
include hh he
theorem rest_val (st : Stored W i key (vs ++ [pA, cA]) K y) (hW : Based (boundData.tail ++ Q.data i key vs) W) :
    ((Q.rest i key vs K often).val W e : F) = rest Q K often (KL.flat (KL.tops vs) (vs.map e)) (fun p c => y (vs.map e ++ [p, c]))
      (first W.weights i key (vs.map e)) (fun p c u v => ∑ k ∈ range Q.limbs, 128 ^ k * (W ⟨.cell, i, key ++ "/root"⟩ (k :: (vs.map e ++ [p, c, u, v])) : F))
      (e pA) (e cA) (e pB) (e cB) := by
  have z1 : K.features - 1 + 1 = K.features := K.axes.1; have z2 : K.columns - 1 + 1 = K.columns := K.axes.2.1
  have d := hW.data
  simp only [boundData, Heads.data, List.tail_cons, List.cons_append, List.nil_append, List.forall_mem_cons] at d
  have at2 {a b} (ha : a ≤ 1) (hb : b ≤ 63) : Inside (vs.map e ++ [a, b]) (vs ++ [pA, cA]) := by
    rw [Inside, KL.tops, List.map_append]; exact List.rel_append (Ok.tops he _) (by simp; omega)
  have eye := d.1 [e pA, e cA, e pB, e cB] (Ok.tops he [pA, cA, pB, cB])
  have s1 := d.2.1 _ (at2 (he pA) (he cA)); have s2 := d.2.1 _ (at2 (he pB) (he cB)); have r := d.2.2.1 _ (Ok.tops he vs)
  have y1 := st _ (at2 (he pA) (he cA)); have y2 := st _ (at2 (he pB) (he cB))
  by_cases f : key = "k" <;> rcases hh with rfl | rfl <;> simp [-mem_range, f, KL.flat] at eye s1 s2 r y1 y2 <;>
    simp +contextual [-mem_range, Ten.Heads.rest, Ten.Heads.root, rest, first, datum, f, z1, z2, eye, s1, s2, r, y1, y2, Heads.room, KL.flat, mul_comm (often : F)]
omit he
theorem four {l} (m : Inside l (vs ++ [pA, cA, pB, cB])) : ∃ e, Ok e ∧ l = vs.map e ++ [e pA, e cA, e pB, e cB] := by
  obtain ⟨e, he, rfl⟩ := exists_env (List.Nodup.of_map (·.name) (by rcases hh with rfl | rfl <;> simp)) m
  exact ⟨e, he, by simp⟩
omit hh in
theorem rest_congr {h y f r r' p c p' c'} (a : ∀ u < 2, ∀ v < 64, r p c u v = r' p c u v ∧ r p' c' u v = r' p' c' u v) :
    rest Q K often h y f r p c p' c' = rest Q K often h y f r' p c p' c' := by
  unfold rest
  rw [sum_congr (s₁ := range 2) rfl fun u m => sum_congr rfl fun v k => by rw [(a u (mem_range.1 m) v (mem_range.1 k)).1, (a u (mem_range.1 m) v (mem_range.1 k)).2]]
omit hh in
theorem small_iff (p : Q.bits ≤ 41) {x} : Spelled ((Q.bits + 5 + 6) / 7) (x - (0 - 2 ^ (Q.bits + 4))) ∧ Spelled ((Q.bits + 5 + 6) / 7) (2 ^ (Q.bits + 4) - 1 - x) ↔
    Among (-2 ^ (Q.bits + 4)) (2 ^ (Q.bits + 4) - 1) x := by
  have := two_pow_pos (Q.bits + 4)
  have : (2 : ℤ) ^ (Q.bits + 4 + 1) ≤ 128 ^ ((Q.bits + 5 + 6) / 7) := by
    rw [show (128 : ℤ) = 2 ^ 7 from rfl, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  simpa using between_iff (x := x) (a := -2 ^ (Q.bits + 4)) (b := 2 ^ (Q.bits + 4) - 1) (n := (Q.bits + 5 + 6) / 7) (by omega) (by omega) (by omega)
omit hh in
theorem rules_iff : (Q.rules i key vs K often).Hold W ↔ (0 < Q.reach.size → let ax := vs ++ [pA, cA, pB, cB]; let x := Q.rest i key vs K often
    (∀ e, Ok e → let a := W ⟨.cell, i, key ++ "/root"⟩ (vals e (each (Axis.limb Q.limbs :: ax))); 0 ≤ a ∧ a ≤ 127) ∧
    (room ⟨.cell, i, key ++ "/under"⟩ ax ((Q.bits + 5 + 6) / 7) (x - (0 - pow2 (Q.bits + 4)))).Hold W ∧
    (room ⟨.cell, i, key ++ "/over"⟩ ax ((Q.bits + 5 + 6) / 7) (pow2 (Q.bits + 4) - 1 - x)).Hold W) := by
  have all {l} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, .all⟩
  have am (k x y m) : atMost k (vs ++ [pA, cA, pB, cB]) x y m = ⟨k, vs ++ [pA, cA, pB, cB], (m + 6) / 7, y - x⟩ := by simp [atMost]
  rw [Ten.Heads.rules]; split_ifs with z
  · exact iff_of_true (fun _ _ => ⟨nofun, nofun, nofun⟩) (by omega)
  simp only [all, Ten.Heads.rooms, am, List.map_cons, List.forall_mem_cons, Nat.pos_of_ne_zero z, true_imp_iff]
  exact and_congr ⟨fun h e he => (h e he).within _ (.head _), fun h e he => ⟨nofun, nofun, List.forall_mem_singleton.2 (h e he)⟩⟩
    (and_congr_right fun _ => and_iff_left nofun)
variable (p : Q.bits ≤ 41)
include p
theorem reach_of (st : Stored W i key (vs ++ [pA, cA]) K y) (hW : Based (boundData.tail ++ Q.data i key vs) W) (h : (Q.rules i key vs K often).Hold W)
    (some : 0 < Q.reach.size) (l) (m : Inside l vs) : Reaches Q K often (KL.flat (KL.tops vs) l) (fun p c => y (l ++ [p, c])) (first W.weights i key l) := by
  obtain ⟨a, b, c⟩ := rules_iff.1 h some
  refine ⟨fun p c u v => ∑ k ∈ range Q.limbs, 128 ^ k * (W ⟨.cell, i, key ++ "/root"⟩ (k :: (l ++ [p, c, u, v])) : F), fun u _ v _ u' _ v' _ => ?_⟩
  obtain ⟨e, he, x⟩ := four hh (l := l ++ [u, v, u', v']) (by rw [Inside, KL.tops, List.map_append]; exact List.rel_append m (by simp; omega))
  obtain ⟨rfl, z⟩ := List.append_inj' x rfl; clear x; cases z
  have g : ∀ v ∈ vs ++ [pA, cA, pB, cB], v.name ≠ 26 := by rcases hh with rfl | rfl <;> simp
  exact ⟨by simpa using limbs_in a g he, (small_iff p).1 ⟨by simpa [rest_val he hh st hW] using room_has b g he, by simpa [rest_val he hh st hW] using room_has c g he⟩⟩
theorem reach_fill {T} (h : 0 < Q.reach.size → ∀ l, Inside l vs → Reaches Q K often (KL.flat (KL.tops vs) l) (fun p c => y (l ++ [p, c])) (first T i key l)) :
    Fills (KeyedAt i [key ++ "/root", key ++ "/under", key ++ "/over"]) fun W => Stored W i key (vs ++ [pA, cA]) K y →
      Based (boundData.tail ++ Q.data i key vs) W → W.weights = T → (Q.rules i key vs K often).Hold W := by
  by_cases some : 0 < Q.reach.size; swap; · exact .none fun _ _ _ _ => rules_iff.2 (absurd · some)
  choose! r hr using h some
  let cut (g : List ℕ → ℕ → ℕ → ℕ → ℕ → F) (l : List ℕ) := let v := l.drop vs.length; g (l.take vs.length) (v.getD 0 0) (v.getD 1 0) (v.getD 2 0) (v.getD 3 0)
  have at' (g) (e : Env) (a b c d) : cut g (vs.map e ++ [a, b, c, d]) = g (vs.map e) a b c d := by simp [cut]
  let x := cut fun l => rest Q K often (KL.flat (KL.tops vs) l) (fun p c => y (l ++ [p, c])) (first T i key l) (r l)
  have k (l) (m : Inside l (vs ++ [pA, cA, pB, cB])) : Spelled Q.limbs (cut r l) ∧ Among (-2 ^ (Q.bits + 4)) (2 ^ (Q.bits + 4) - 1) (x l) := by
    obtain ⟨e, he, rfl⟩ := four hh m
    simpa only [x, at'] using hr _ (Ok.tops he _) _ (Nat.lt_succ_of_le (he pA)) _ (Nat.lt_succ_of_le (he cA)) _ (Nat.lt_succ_of_le (he pB)) _ (Nat.lt_succ_of_le (he cB))
  refine ((fill_spelled _ _ _ _ fun l m => (k l m).1).appendAt ((fill_room' _ _ _ _ fun l m => ((small_iff p).2 (k l m).2).1).appendAt
    (fill_room' _ _ _ _ fun l m => ((small_iff p).2 (k l m).2).2) (by simp)) (by simp)).imp fun W ⟨a, b, c⟩ st hW u => ?_
  have v (e) (he : Ok e) : ((Q.rest i key vs K often).val W e : F) = x (vs.map e ++ [e pA, e cA, e pB, e cB]) := by
    have := he pA; have := he cA; have := he pB; have := he cB
    rw [rest_val he hh st hW, u]; simp only [x, at']
    refine rest_congr fun _ _ _ _ => ⟨(a.2 _ ?_).trans (at' ..), (a.2 _ ?_).trans (at' ..)⟩ <;>
      (rw [Inside, KL.tops, List.map_append]; exact List.rel_append (Ok.tops he _) (by simp at *; omega))
  exact rules_iff.2 fun _ => ⟨fun _ _ => a.1 _, b _ fun e he => by simp [v e he], c _ fun e he => by simp [v e he]⟩
end

variable {S : Settings} {T : Tensors}
theorem head_data {j} (hj : j < S.layers.size) (d : Based (onceData S) W) : Based (boundData.tail ++ (S.block (j + 1)).q.data (j + 1) "q" [gA, hA]) W ∧
    Based (boundData.tail ++ (S.block (j + 1)).k.data (j + 1) "k" [hA]) W :=
  have sub {E : Data} (m : E ⊆ _) : Based (boundData.tail ++ E) W := d.mono (List.append_subset.2 ⟨List.subset_append_left ..,
    fun _ k => List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_append_left _ (m k)⟩)⟩)
  ⟨sub (List.subset_append_left ..), sub (List.subset_append_right ..)⟩
theorem cap_is {q} (m : q ∈ caps S i) : ∃ key vs cap, ∃ K : Coding, q = ⟨key, vs, K.gauge, K.column, cap⟩ ∧ vs.Nodup ∧ ∀ v ∈ vs, v.name ≠ 26 ∧ v.name ≠ 6 ∧ v.name ≠ 34 := by
  obtain ⟨K, ⟨g, c⟩, good, -⟩ := caps_are q m
  exact ⟨_, _, _, K, by rw [← g, ← c], .of_map _ good.1, good.2⟩
def keys (S : Settings) (i : ℕ) : List String := (ranges S i).flatMap (·.keys) ++ ((caps S i).flatMap (shortKeys ·.key) ++
  (["q/root", "q/under", "q/over"] ++ ["k/root", "k/under", "k/over"]))
variable (ok : S.ok) (t : Taken S)
include ok t
theorem meant_of (h : (body S).Format T) : Meant S T := by
  obtain ⟨W, b, rfl, H⟩ := h
  obtain ⟨B, more⟩ := once_iff.1 H
  have st (i) (hi : i ≤ S.layers.size) (x) (m : x ∈ coded S i) : Stored W i x.1 x.2.1 x.2.2.1 (seen S W.weights x.2.2.1 i x.1) := fun l hl a ha c hc =>
    congrArg _ ((stored ok b B hi x m).2 l hl a (mem_range.1 ha) c (mem_range.1 hc)).1
  have top := B.of_all (.head _)
  refine ⟨fun j hj => ?_, fun v hv c hc => ?_, fun v hv => short_of (st 0 (by omega) _ (.head _)) (by simp) t.head (by simp)
    ⟨top.of_all (.tail _ (.head _)), fun q m => more 0 (by omega) q (List.mem_flatMap.2 ⟨_, .head _, m⟩)⟩ _ (by simp [Inside]; omega)⟩
  · have A := once_at H hj
    refine ⟨ranges_hold (S.block_ok ok hj) b A, fun q m => ?_, ?_, ?_⟩
    · have s := st _ hj _ (List.mem_map_of_mem m); have r := (cap_rules A m).of_all (.tail _ (.head _))
      have u q k := more (j + 1) (by omega) q (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, k⟩); have one := t.bars j hj q m
      obtain ⟨key, vs, cap, K, rfl, apart, good⟩ := cap_is m
      simp only [codeOf_gauge, K.axes.2.2.2.2.2.2.2.2] at *
      exact short_of s good one apart ⟨r, u⟩
    · exact reach_of (.inl rfl) (t.reach j hj _ (.head _)).1 (codeOf_gauge S.code ▸ st _ hj _ (.head _)) (head_data hj b).1
        (A.of_all (List.mem_append_right _ (.head _)))
    · exact reach_of (.inr rfl) (t.reach j hj _ (.tail _ (.head _))).1 (codeOf_gauge S.code ▸ st _ hj _ (.tail _ (.head _))) (head_data hj b).2
        (A.of_all (List.mem_append_right _ (.tail _ (.head _))))
  · have z := S.code.axes; have : 0 < S.code.columns := by omega
    have := (top.of_all (.head _) _ (((ok_zero.update (v := word) (i := v) (by simp; omega)).update (v := S.code.axis) (i := c / S.code.columns)
      (Nat.le_of_lt_succ ((Nat.div_lt_of_lt_mul (by rwa [mul_comm])).trans_eq z.1.symm))).update (v := S.code.column) (Nat.le_of_lt_succ ((Nat.mod_lt c this).trans_eq z.2.1.symm)))).within _ (.head _)
    simpa [World.weights, -Coding.column_top, z.2.1, Nat.div_add_mod] using this
theorem keys_apart {j} (hj : j < S.layers.size) : (keys S (j + 1)).Nodup := by
  have o := of_decide_eq_true (S.block_ok ok hj); have n := (t.none j hj).1
  have b := o.1.2.2.2.2.2.2; have h q m := (of_decide_eq_true (o.2.2.1 q m)).2.2.1; have r R m := (of_decide_eq_true (o.2.1.2.2.2 R m)).2.2.2.2.2.2.1
  clear o; unfold keys ranges caps shorts at *; generalize S.block (j + 1) = L at *
  cases R : L.router <;> simp [Block.halves, R] at n h r <;>
    simp [Block.halves, R, n, h, r, b, Half.ranges, Half.caps, ranged, Range.keys, shortKeys]
theorem data_based : (∀ q ∈ onceData S, q.1.kind = .data) ∧ ∃ V, Based (onceData S) V := by
  have e : onceData S = boundData.tail ++ (List.range S.layers.size).flatMap fun j => (S.block (j + 1)).q.data (j + 1) "q" [gA, hA] ++ (S.block (j + 1)).k.data (j + 1) "k" [hA] :=
    congrArg _ (List.flatMap_congr fun j m => by simp [(t.none j (List.mem_range.1 m)).2.2])
  have small {Q : Heads} {i key hs} (o : Q.ok) (a : Q.bits ≤ 41 ∧ within Q.reach (2 ^ 41)) : ∀ x ∈ Q.data i key hs, ∀ l, |x.2.2 l| ≤ 2 ^ 126 :=
    List.forall_mem_cons.2 ⟨fun l => (within_le (of_decide_eq_true o).1 _).trans (by norm_num), List.forall_mem_singleton.2 fun l => by
      have := within_le a.2 (KL.flat (KL.tops hs) l); have := abs_le.1 (abs_mul_le this this); have := two_pow_pos (Q.bits + 4)
      have := two_pow_le (Nat.add_le_add_right a.1 4); simp only [sq, abs_le]; omega⟩
  have kinds : ∀ q ∈ onceData S, q.1.kind = .data := by simp only [e, List.forall_mem_append, List.forall_mem_flatMap]; simp [boundData, Heads.data]
  refine ⟨kinds, (based (W := 0) (by simp [Spec.prime]) kinds ?_ (e ▸ List.forall_mem_append.2 ⟨List.forall_mem_singleton.2 fun l => by dsimp only; split_ifs <;> simp,
    List.forall_mem_flatMap.2 fun j m => have hj := List.mem_range.1 m; have o := (of_decide_eq_true (S.block_ok ok hj)).1
      List.forall_mem_append.2 ⟨small o.1 (t.reach j hj _ (.head _)), small o.2.1 (t.reach j hj _ (.tail _ (.head _)))⟩⟩)).imp fun _ => And.left⟩
  simp only [e, List.map_append, List.map_flatMap, boundData, Heads.data, List.tail, List.map, List.singleton_append, List.nodup_cons, List.nodup_flatMap]
  exact ⟨by simp, by simp, List.nodup_range.imp fun n => by simp [onFun, n, n.symm]⟩
omit ok t in
theorem ranges_fit : ∀ r ∈ ranges S i, r.limbs = 0 ∨ r.most - r.least < 128 ^ r.limbs := by
  have one key vs bits : (ranged key vs bits).limbs = 0 ∨ (ranged key vs bits).most - (ranged key vs bits).least < 128 ^ (ranged key vs bits).limbs := by
    simp only [ranged]; split_ifs; · exact .inl rfl
    have : (2 : ℤ) ^ (bits - 1 + 1) ≤ 128 ^ ((bits + 6) / 7) := by rw [show (128 : ℤ) = 2 ^ 7 from rfl, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  simp only [ranges, Half.ranges, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap]
  split_ifs <;> simp only [one, implies_true, and_self, List.not_mem_nil, false_imp_iff]
theorem format_of (small : ∀ i key l, 2 * |T i key l| < Spec.prime) (h : Meant S T) : (body S).Format T := by
  obtain ⟨kinds, V, b⟩ := data_based ok t
  have all {l W} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, .all⟩
  have z := S.code.axes
  have top : Fills (KeyedAt 0 _) fun U => U.weights = T → (head S).Hold U ∧ ∀ q ∈ strays S 0, (q.rules 0).Hold U :=
    (short_fill (key := "head/lines") (vs := [word]) (by simp) t.head (y := seen S T S.code 0 "head/lines") fun
      | [v], .cons m .nil => h.head v (by have := S.dims.fit; simp at m; omega)).imp fun U ⟨st, a, c⟩ u => ⟨all.2 (List.forall_mem_cons.2 ⟨fun e he => ?_, List.forall_mem_singleton.2 a⟩), by simpa [strays, coded] using c⟩
  swap
  · have a : e (gaugeAxis S.code.features) < S.code.features := by have := he (gaugeAxis S.code.features); simp at this z; omega
    have := he S.code.column; have := he S.code.axis; have := he word; have := S.dims.fit
    refine ⟨List.forall_mem_singleton.2 ?_, nofun, List.forall_mem_singleton.2 ?_⟩
    · rw [Ex.val_sub, ← cast_eq]
      have := st [e word] (Ok.tops he [word]) _ (mem_range.2 a) (e S.code.column) (mem_range.2 (by omega))
      simp only [String.reduceAppend, List.cons_append, List.nil_append] at this
      simp +contextual [this, seen, gauged, lineAt, u, a, -Coding.axis_top, -Coding.column_top, z]
      exact sum_congr rfl fun _ m => (if_pos (mem_range.1 m)).symm
    · simpa [← u, World.weights, -Coding.column_top, z.2.1] using h.bytes (e word) (by simp at *; omega) (S.code.columns * e S.code.axis + e S.code.column) (by nlinarith)
  have later (j) : Fills (KeyedAt (j + 1) (keys S (j + 1))) fun U => j < S.layers.size → Based (onceData S) U → U.weights = T →
      (Rules.all [onceAt S (j + 1), narrower S (j + 1)]).Hold U ∧ ∀ q ∈ strays S (j + 1), (q.rules (j + 1)).Hold U := if hj : j < S.layers.size then ?_ else .none fun _ x => absurd x hj
  · obtain ⟨f, hf⟩ := (top.and (Fills.all later fun _ _ _ a b => Nat.succ.inj (a.1.symm.trans b.1)) fun _ a ⟨_, b⟩ => nomatch a.1.symm.trans b.1).world (D := onceData S)
      (by rintro x m (a | ⟨_, a⟩) <;> exact nomatch (kinds x m).symm.trans a.2.1)
    obtain ⟨b, ⟨a, a'⟩, same, -⟩ := hf (fun n => if n.kind = .weight then T n.layer n.key else V n)
      ⟨fun n l => by split_ifs; exacts [small .., b.small ..], fun q m l hl => by rw [if_neg (by simp [kinds q m]), b.data q m l hl]⟩
    have u : World.weights (f _) = T := funext₂ fun i key => same _ (by simp [KeyedAt, Keyed])
    exact ⟨_, b, u, once_iff.2 ⟨.all (List.forall_mem_cons.2 ⟨(a u).1, List.forall_mem_map.2 fun j m => (a' j (List.mem_range.1 m) b u).1⟩),
      fun | 0, _ => (a u).2 | j + 1, m => (a' j (by omega) b u).2⟩⟩
  have n := keys_apart ok t hj; have L := h.layers j hj
  have cap (q) (m : q ∈ caps S (j + 1)) : Fills (KeyedAt (j + 1) (shortKeys q.key)) fun U => U.weights = T → Stored U (j + 1) q.key q.lines (codeOf q.gauge) (seen S T (codeOf q.gauge) (j + 1) q.key) ∧
      (q.rules (j + 1)).Hold U ∧ ∀ x ∈ strayRooms (j + 1) q.key q.lines (codeOf q.gauge) 1, (x.rules (j + 1)).Hold U := by
    have one := t.bars j hj q m; have s := L.caps q m
    obtain ⟨key, vs, cap, K, rfl, apart, good⟩ := cap_is m
    have z := K.axes
    simp only [codeOf_gauge, Cap.rules, z.2.2.2.2.2.2.2.2] at *
    refine (short_fill good one s).imp fun U ⟨st, a, c⟩ u => ⟨st, all.2 (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩, List.forall_mem_singleton.2 a⟩), c⟩
    have a : e (gaugeAxis K.features) < K.features := by have := he (gaugeAxis K.features); simp at this z; omega
    have := he K.column
    rw [Ex.val_sub, ← cast_eq]
    simp [st _ (Ok.tops he _) _ (mem_range.2 a) (e K.column) (mem_range.2 (by omega)), seen, gauged, lineAt, u, a, K.axes]
  refine ((Fills.list (fun r m => Range.fill (L.ranges r m) (ranges_fit r m)) n.of_append_left).appendAt ((Fills.list cap n.of_append_right.of_append_left).appendAt
    ((reach_fill (key := "q") (.inl rfl) (t.reach j hj _ (.head _)).1 L.q).appendAt (reach_fill (key := "k") (.inr rfl) (t.reach j hj _ (.tail _ (.head _))).1 L.k))
    fun _ x y => List.disjoint_of_nodup_append n.of_append_right x y) fun _ x y => List.disjoint_of_nodup_append n x y).imp fun U ⟨a, c, q, k⟩ _ d u => ⟨?_, ?_⟩
  · simp only [all, onceAt, narrower, t.none j hj, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    exact ⟨⟨⟨fun r m => a r m (by rw [u]), fun r m => (c r m u).2.1⟩, q (codeOf_gauge S.code ▸ (c _ (.head _) u).1) (head_data hj d).1 u,
      k (codeOf_gauge S.code ▸ (c _ (.tail _ (.head _)) u).1) (head_data hj d).2 u, nofun⟩, ⟨nofun, nofun⟩, nofun⟩
  · exact List.forall_mem_flatMap.2 (List.forall_mem_map.2 fun r m => (c r m u).2.2)
omit ok t

/-- With the ends: the head's lines past the vocabulary are 0, and the embedding has its range. -/
structure Formatted (S : Settings) (T : Tensors) : Prop extends Meant S T where
  past : ∀ v < Dims.lines, Dims.used ≤ v → ∀ c < S.code.features * S.code.columns, T 0 "head/lines" [v, c] = 0
  embedding : ∀ v < Dims.lines, ∀ c < Dims.width, -2 ^ (S.embedding - 1) ≤ T 0 "embedding/lines" [v, c] ∧ T 0 "embedding/lines" [v, c] ≤ 2 ^ (S.embedding - 1) - 1
/-- All models of these settings have one format. -/
theorem format_at (B q) : ((Ends.Model.ofTen S).at B q).Format = (Ends.Model.ofTen S).Format := rfl
theorem format_every (P n B q) : ((Ends.Model.ofEvery S P n).at B q).Format = (Ends.Model.ofTen S).Format := rfl
include ok t in
theorem format_iff (small : ∀ i key l, 2 * |T i key l| < Spec.prime) : (Ends.Model.ofTen S).Format T ↔ Formatted S T := by
  have z := S.code.axes; have := S.dims.fit
  have a : (Ends.Model.ofTen S).lines = Dims.lines := S.dims.lines_eq
  have b : (Ends.Model.ofTen S).channels = Dims.width := Nat.sub_add_cancel (by omega)
  have c : (Ends.Model.ofTen S).inputs = S.code.features * S.code.columns := Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
  have d : (Ends.Model.ofTen S).embedding = (-2 ^ (S.embedding - 1), 2 ^ (S.embedding - 1) - 1) := by simp [Ends.Model.ofTen, Ends.Model.ofPair, Every.flat, body]
  rw [Ends.Model.Format]; simp only [Ends.Model.Short, a, b, c, d]
  refine ⟨fun ⟨f, h⟩ => ⟨meant_of ok t f, fun v hv u c hc => ?_, fun v hv => (h v hv).2.1⟩, fun h => ⟨format_of ok t small h.1, fun v hv =>
    ⟨⟨nofun, nofun, fun u => ?_⟩, h.embedding v hv, fun c hc => ⟨(h.bytes v hv c hc).1, (h.bytes v hv c hc).2, ⟨zero_le_one, (by decide : (1 : ℤ) ≤ 127)⟩, le_rfl, zero_le_one⟩⟩⟩⟩
  · have := (h v hv).1.2.2 fun _ => u
    rw [if_neg fun x => absurd x.1 (not_lt.2 u)] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ((single_le_sum (f := fun c => T 0 "head/lines" [v, c] ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hc)).trans this) (sq_nonneg _))
  · rw [if_neg fun x => absurd x.1 (not_lt.2 (u rfl)), sum_eq_zero fun c m => by rw [h.past v hv (u rfl) c (mem_range.1 m)]; rfl]; rfl
end Readable.Direct.Once
