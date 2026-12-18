-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowIntegerRules.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondTen
import KL.TenBlank
/-! The one-time rules of the integer transformer, without their advice. -/
namespace KL.Ten.Allowed
open Finset Function Spec Ends
open Ints hiding Heads Norm word
open Nemotron (each vals_each update_other Axis.limb)
open Llama (pA cA member)
open Conditions (Everywhere codedInner WithinReach gaugeOf)
variable {S : Settings} {W : World} {Q : Heads} {i n : ℕ} {key : String} {hs : List Var} {K : Coding} {often : ℤ} {e : Env} {w : String → List ℕ → ℤ} {T : Tensors}
theorem ev_nil {P} : Everywhere [] P ↔ P [] := by simp [Everywhere]
theorem ev_cons {n s P} : Everywhere (n :: s) P ↔ ∀ a < n, Everywhere s fun l => P (a :: l) :=
  ⟨fun h a p l q => h _ (.cons p q), fun h l q => by match l, q with | a :: l, .cons p q => exact h a p l q⟩
theorem le_ev {s} {P : List ℕ → Prop} : (∀ l, List.Forall₂ (· ≤ ·) l s → P l) ↔ Everywhere (s.map (· + 1)) P := by
  simp [Everywhere, List.forall₂_map_right_iff, Nat.lt_succ_iff]
theorem gauge_eq (K : Coding) : (gaugeOf K).1 = K.gauge ∧ (gaugeOf K).2 = K.off := by
  cases K <;> exact ⟨rfl, rfl⟩
theorem inner_eq [Dims] (K : Coding) (w : List ℕ → ℤ) (u v) : codedInner K w u v =
    ∑ a ∈ range K.features, ∑ c ∈ range K.columns, gauged K.gauge (fun k => w (u ++ k)) a c * gauged K.gauge (fun k => w (v ++ k)) a c := by
  simp only [codedInner, Conditions.innerOver, gauged, gauge_eq K, K.sizes.1]
theorem spelled {x : ℕ → ℤ} : ∀ {n}, (∀ j < n, 0 ≤ x j ∧ x j ≤ 127) → 0 ≤ ∑ j ∈ range n, 128 ^ j * x j ∧ ∑ j ∈ range n, 128 ^ j * x j < 128 ^ n
  | 0, _ => by simp
  | n + 1, h => by
    have := spelled (x := x) (n := n) fun j m => h j (by omega); have k := h n (by omega); have p : (0 : ℤ) < 128 ^ n := by positivity
    rw [sum_range_succ, pow_succ]; constructor <;> nlinarith
/-! ## Caps of any size -/
theorem cap_stored {q : Cap} {D} (ok : Cap.ok {q with cap := 0}) (hW : Spec.Based D W) (h : (q.rules i).Hold W) (hw : q.Bytes (W.weights i)) {l} (hl : List.Forall₂ (· ≤ ·) l (tops q.lines)) {a c} (m : a < q.gauge.length) (m' : c ≤ q.channel.top) :
    W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (l ++ [a, c]) = gauged q.gauge (fun k => W.weights i q.key (l ++ k)) a c ∧ |W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (l ++ [a, c])| ≤ 960 * 128 := by
  have o := of_decide_eq_true ok
  dsimp only at o
  obtain ⟨e, he, rfl⟩ := exists_env o.1 hl
  have b := (Cap.parts ok hw he).2.1 a m c (by dsimp only; omega)
  have he := (he.update (v := gaugeAxis q.gauge.length) (i := a) (by simp; omega)).update m'
  have z := (h.of_all (.head _) _ he).zero _ (.head _)
  have p := (Cap.parts ok hw he).1
  dsimp only at p b
  rw [Ex.val_sub, p] at z
  values [update_other (u := gaugeAxis _) (v := q.channel) (by simp [o.2.2.1]), map_update (v := q.channel) fun v m => o.2.2.1 ▸ (o.2.1 v m).2.1, map_update (v := gaugeAxis _) fun v m => (o.2.1 v m).2.2] at z
  have := eq_of_small z (hW.small ..) (b.trans (by norm_num))
  exact ⟨this, this ▸ b⟩
theorem cap_holds {q : Cap} {D} (ok : Cap.ok {q with cap := 0}) (pos : 0 ≤ q.cap) (hW : Spec.Based D W) (h : (q.rules i).Hold W) (hw : q.Bytes (W.weights i)) : q.Holds (W.weights i) := fun l hl => by
  have o := of_decide_eq_true ok
  dsimp only at o
  obtain ⟨e, he, rfl⟩ := exists_env o.1 hl
  obtain ⟨-, b, s⟩ := Cap.parts ok hw he
  have s := s (fun a m c m' => (cap_stored ok hW h hw hl m (Nat.le_of_lt_succ m')).1) _ rfl
  dsimp only at b s
  have b := abs_le.1 (abs_sum_le (A := 8192 * (960 * 128 * (960 * 128))) fun a m => (abs_sum_le fun c m' => abs_mul_le (b a m c m') (b a m c m')).trans (by omega))
  have := room_nonneg (h.of_all (.tail _ (.head _))) (fun v m => (o.2.1 v m).1) (by omega) he
  simp only [Ex.val_sub, s, Ex.val_num, Capped, sq, abs_le] at this ⊢
  omega
theorem caps_shape : ∀ q ∈ caps S i, Cap.ok {q with cap := 0} ∧ 0 ≤ q.cap ∧ q.among (ranges S i) := by
  have z := S.code.axes.2.2.2.2.2.2.2.2; have z' := (S.block i).code.axes.2.2.2.2.2.2.2.2
  simp only [caps, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.forall_mem_cons]
  refine ⟨⟨⟨cap_ok (by simp) (by simp), Coding.cap_nonneg .., decide_eq_true ⟨_, .head _, rfl, by simp [ranged, tops, z], by simp [ranged]⟩⟩,
    ⟨cap_ok (by simp) (by simp), Coding.cap_nonneg .., decide_eq_true ⟨_, .tail _ (.head _), rfl, by simp [ranged, tops, z], by simp [ranged]⟩⟩, fun x m => ?_⟩, fun q m x k => ?_⟩
  · obtain ⟨n, m⟩ := List.mem_ite_nil_right.1 m; obtain rfl := List.mem_singleton.1 m
    exact ⟨cap_ok (by simp) (by simp), Coding.cap_nonneg .., decide_eq_true ⟨_, .tail _ (.tail _ (.head _)), by simp [n, ranged, tops, z]⟩⟩
  · obtain ⟨n, k⟩ := List.mem_ite_nil_left.1 k; obtain ⟨key, j, rfl⟩ := List.mem_map.1 k
    exact ⟨cap_ok (by rcases halves_is m with h | h <;> simp [h]) (by simp), Coding.cap_nonneg .., decide_eq_true
      ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨q, m, .tail _ (List.mem_map_of_mem j)⟩), rfl, by simp [n, ranged, tops, z'], by simp [ranged]⟩⟩
/-! ## Heads -/
def firstOf (key : String) (w : String → List ℕ → ℤ) (l x : List ℕ) : ℤ := if key = "k" then w ("first_" ++ key) (l ++ x) else 0
def restOf [Dims] (Q : Heads) (key : String) (hs : List Var) (K : Coding) (often : ℤ) (w : String → List ℕ → ℤ) (l : List ℕ) (R : List ℕ → List ℕ → ℤ) (x y : List ℕ) : ℤ :=
  (if x = y then Q.reach.getD (KL.flat (tops hs) l) 0 ^ 2 - 2 ^ (Q.bits + 11) else 0) -
    Q.scale.getD (64 * KL.flat (tops hs) l + x.getLastD 0) 0 * Q.scale.getD (64 * KL.flat (tops hs) l + y.getLastD 0) 0 *
      (often * codedInner K (fun k => w key (l ++ k)) x y + firstOf key w l x * firstOf key w l y) - ∑ p ∈ range 2, ∑ c ∈ range 64, R x [p, c] * R y [p, c]
def HeadsSem [Dims] (Q : Heads) (key : String) (hs : List Var) (K : Coding) (often : ℤ) (w : String → List ℕ → ℤ) : Prop :=
  ∀ l, List.Forall₂ (· ≤ ·) l (tops hs) → WithinReach K Q often (KL.flat (tops hs) l) (fun k => w key (l ++ k)) (firstOf key w l)
theorem within_iff [Dims] (l) : WithinReach K Q often (KL.flat (tops hs) l) (fun k => w key (l ++ k)) (firstOf key w l) ↔ (Q.reach.size ≠ 0 → ∃ R : List ℕ → List ℕ → ℤ,
    ∀ p < 2, ∀ c < 64, ∀ p' < 2, ∀ c' < 64, (-2 ^ Q.bits ≤ R [p, c] [p', c'] ∧ R [p, c] [p', c'] < 128 ^ Q.limbs - 2 ^ Q.bits) ∧
      -2 ^ (Q.bits + 4) ≤ restOf Q key hs K often w l R [p, c] [p', c'] ∧ restOf Q key hs K often w l R [p, c] [p', c'] < 2 ^ (Q.bits + 4)) := by
  simp only [WithinReach, ev_cons, ev_nil, Set.mem_Ico, restOf, Heads.bits, Heads.limbs]
def rootOf (Q : Heads) (W : World) (i : ℕ) (key : String) (l x y : List ℕ) : ℤ := ∑ j ∈ range Q.limbs, 128 ^ j * W ⟨.cell, i, key ++ "/root"⟩ (j :: (l ++ (x ++ y))) - 2 ^ Q.bits
def Stored [Dims] (W : World) (i : ℕ) (key : String) (us : List Var) (K : Coding) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (tops us) → ∀ a < K.features, ∀ c < K.columns,
  W ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c]) = gauged K.gauge (fun k => W.weights i key (l ++ k)) a c ∧ |W ⟨.cell, i, key ++ "/ints_gauge"⟩ (l ++ [a, c])| ≤ 960 * 128
theorem rest_val [Dims] (hh : hs = [gA, hA] ∨ hs = [hA]) (hW : Spec.Based (boundData.tail ++ Q.data i key hs) W) (y : Stored W i key (hs ++ [pA, cA]) K) (he : Ok e) :
    (Q.rest i key hs K often).val W e = restOf Q key hs K often (W.weights i) (hs.map e) (rootOf Q W i key (hs.map e)) [e pA, e cA] [e pB, e cB] := by
  have z1 : K.features - 1 + 1 = K.features := K.axes.1; have z2 : K.columns - 1 + 1 = K.columns := K.axes.2.1
  have up (e : Env) (v : Var) (k) (q : v.name ≠ 11 ∧ v.name ≠ 12) : hs.map (update e v k) = hs.map e := map_update (by rcases hh with rfl | rfl <;> simp <;> omega)
  have root (e u v u' v') : (Q.root i key hs u v u' v').val W e = rootOf Q W i key (hs.map e) [e u, e v] [e u', e v'] := by simp [Heads.root, rootOf]
  have at2 {p c : Var} (hp : p.top = 1) (hc : c.top = 63) : List.Forall₂ (· ≤ ·) (hs.map e ++ [e p, e c]) (tops (hs ++ [pA, cA])) := by
    rw [tops, List.map_append]; exact List.rel_append (Ok.tops he _) (by have := he p; have := he c; simp; omega)
  have s1 : ((held i (key ++ "/ints_gauge") (each (hs ++ [pA, cA, gaugeAxis K.features, K.column])) * held i (key ++ "/ints_gauge") (each (hs ++ [pB, cB, gaugeAxis K.features, K.column]))).sums [gaugeAxis K.features, K.column]).val W e =
      codedInner K (fun k => W.weights i key (hs.map e ++ k)) [e pA, e cA] [e pB, e cB] := by
    rw [inner_eq]; simp [up, z1, z2]
    refine sum_congr rfl fun a m => sum_congr rfl fun c m' => ?_
    have u := (y _ (at2 (p := pA) (c := cA) rfl rfl) a (mem_range.1 m) c (mem_range.1 m')).1
    have v := (y _ (at2 (p := pB) (c := cB) rfl rfl) a (mem_range.1 m) c (mem_range.1 m')).1
    simp at u v; rw [u, v]
  have s2 : ((Q.root i key hs pA cA pI cI * Q.root i key hs pB cB pI cI).sums [pI, cI]).val W e =
      ∑ p ∈ range 2, ∑ c ∈ range 64, rootOf Q W i key (hs.map e) [e pA, e cA] [p, c] * rootOf Q W i key (hs.map e) [e pB, e cB] [p, c] := by simp [root, up]
  have eye := hW.datum (vs := [pA, cA, pB, cB]) he (.head _)
  have r : W ⟨.data, i, key ++ "/reach"⟩ (hs.map e) = Q.reach.getD (KL.flat (tops hs) (hs.map e)) 0 ^ 2 - 128 * 2 ^ (Q.bits + 4) := hW.data _ (.tail _ (.tail _ (.head _))) _ (Ok.tops he _)
  have sc {p c : Var} (hp : p.top = 1) (hc : c.top = 63) : W ⟨.data, i, key ++ "/scale"⟩ (hs.map e ++ [e p, e c]) = Q.scale.getD (64 * KL.flat (tops hs) (hs.map e) + e c) 0 :=
    (hW.data _ (.tail _ (.head _)) _ (at2 hp hc)).trans (by rcases hh with rfl | rfl <;> rfl)
  have s3 : (if key = "k" then weight i ("first_" ++ key) (each (hs ++ [pA, cA])) * weight i ("first_" ++ key) (each (hs ++ [pB, cB])) else 0).val W e =
      firstOf key (W.weights i) (hs.map e) [e pA, e cA] * firstOf key (W.weights i) (hs.map e) [e pB, e cB] := by unfold firstOf; split_ifs <;> simp
  values [Heads.rest, s1, s2, s3, eye, val_given, r, List.getD_cons_zero, List.getD_cons_succ, sc (p := pA) (c := cA) rfl rfl, sc (p := pB) (c := cB) rfl rfl]
  simp only [restOf, List.cons.injEq, and_true, List.getLastD_cons, List.getLastD_nil]
  split_ifs <;> ring
theorem am (k x y m) : atMost k (hs ++ [pA, cA, pB, cB]) x y m = ⟨k, hs ++ [pA, cA, pB, cB], (m + 6) / 7, y - x⟩ := by simp [atMost]
theorem foldl_max {P : ℤ → Prop} : ∀ {l : List ℤ} {a}, P a → (∀ x ∈ l, P x) → P (l.foldl max a)
  | [], _, h, _ => h
  | x :: l, a, h, k => foldl_max (l := l) (a := max a x) (by rcases max_choice a x with e | e <;> rw [e]; exacts [h, k x (.head _)]) fun y m => k y (.tail _ m)
theorem often_inner [Dims] {B C : ℤ} {y : List ℕ → ℤ} {u v} (hB : |B| ≤ 2 ^ 28) (hC : C ≤ 2 ^ 82) (a : codedInner K y u u ≤ C) (b : codedInner K y v v ≤ C) : |-(-B ^ 2 / C) * codedInner K y u v| ≤ 2 ^ 83 := by
  have c : |codedInner K y u v| ≤ C := by
    simp only [inner_eq, ← sum_product'] at a b ⊢
    have s := sum_mul_sq_le_sq_mul_sq (range K.features ×ˢ range K.columns) (fun q => gauged K.gauge (fun k => y (u ++ k)) q.1 q.2) fun q => gauged K.gauge (fun k => y (v ++ k)) q.1 q.2
    simp only [← sq] at a b
    have z := (sum_nonneg fun _ _ => sq_nonneg _).trans a
    exact abs_le_of_sq_le_sq (s.trans ((mul_le_mul a b (sum_nonneg fun _ _ => sq_nonneg _) z).trans_eq (sq C).symm)) z
  rcases ((abs_nonneg _).trans c).eq_or_lt with z | z; · simp [← z]
  have d := Int.lt_ediv_add_one_mul_self (-B ^ 2) z; have n := Int.ediv_mul_le (-B ^ 2) z.ne'
  have := abs_le.1 (abs_mul_le hB hB); have := sq_nonneg B
  refine (abs_mul_le le_rfl c).trans ?_
  rw [← abs_of_pos z, ← abs_mul, abs_of_pos z, abs_le]; constructor <;> nlinarith
theorem heads_of [Dims] (o : Q.ok) (p1 : ∀ r ∈ Q.reach, |r| ≤ 2 ^ 41) (hh : hs = [gA, hA] ∨ hs = [hA]) (hW : Spec.Based (boundData.tail ++ Q.data i key hs) W) (h : (Q.rules i key hs K often).Hold W)
    (f : ∀ l, List.Forall₂ (· ≤ ·) l (tops hs) → ∀ a < 2, ∀ c < 64, |firstOf key (W.weights i) l [a, c]| ≤ 2 ^ 22 ∧ ∀ a' < 2, ∀ c' < 64, |often * codedInner K (fun k => W.weights i key (l ++ k)) [a, c] [a', c']| ≤ 2 ^ 83)
    (y : Stored W i key (hs ++ [pA, cA]) K) : HeadsSem Q key hs K often (W.weights i) := by
  intro l hl
  refine (within_iff l).2 fun p0 => ⟨rootOf Q W i key l, fun a ha c hc a' ha' c' hc' => ?_⟩
  rw [Heads.rules, if_neg p0] at h
  have bits : Q.bits ≤ 42 := Nat.size_le.2 (by
    have := foldl_max (P := (· ≤ 2 ^ 41)) (l := Q.reach.toList) (a := 0) (by norm_num) fun x m => (abs_le.1 (p1 x (by simpa using m))).2
    rw [Array.foldl_toList] at this; omega)
  have limbs (l) (hl : List.Forall₂ (· ≤ ·) l (tops (Axis.limb Q.limbs :: (hs ++ [pA, cA, pB, cB])))) : 0 ≤ W ⟨.cell, i, key ++ "/root"⟩ l ∧ W ⟨.cell, i, key ++ "/root"⟩ l ≤ 127 := by
    obtain ⟨e, he, rfl⟩ := exists_env (List.Nodup.of_map (·.name) (by rcases hh with rfl | rfl <;> simp)) hl
    have := (h.of_all (.head _) e he).within _ (.head _)
    simpa only [vals_each] using this
  have all {a c a' c'} (_ : a < 2) (_ : c < 64) (_ : a' < 2) (_ : c' < 64) : List.Forall₂ (· ≤ ·) (l ++ [a, c, a', c']) (tops (hs ++ [pA, cA, pB, cB])) := by rw [tops, List.map_append]; exact List.rel_append hl (by simp; omega)
  have root {a c a' c'} (h1 : a < 2) (h2 : c < 64) (h3 : a' < 2) (h4 : c' < 64) : -2 ^ Q.bits ≤ rootOf Q W i key l [a, c] [a', c'] ∧ rootOf Q W i key l [a, c] [a', c'] < 128 ^ Q.limbs - 2 ^ Q.bits := by
    have := spelled (x := fun j => W ⟨.cell, i, key ++ "/root"⟩ (j :: (l ++ [a, c, a', c']))) (n := Q.limbs) fun j m => limbs _ (.cons (by simp; omega) (all h1 h2 h3 h4))
    simp only [rootOf, List.cons_append, List.nil_append]; constructor <;> linarith [this.1, this.2]
  refine ⟨root ha hc ha' hc', ?_⟩
  have b0 := two_pow_le bits; have b1 := two_pow_pos Q.bits; have b2 := pow_le_pow_right₀ (a := (128 : ℤ)) (by omega) (show Q.limbs ≤ 7 by unfold Heads.limbs; omega)
  have low {a c a' c'} (h1 : a < 2) (h2 : c < 64) (h3 : a' < 2) (h4 : c' < 64) : |rootOf Q W i key l [a, c] [a', c']| ≤ 2 ^ 49 := by have := root (a := a) (c := c) (a' := a') (c' := c') h1 h2 h3 h4; rw [abs_le]; omega
  have small : |restOf Q key hs K often (W.weights i) l (rootOf Q W i key l) [a, c] [a', c']| ≤ 2 ^ 126 := by
    have r : |Q.reach.getD (KL.flat (tops hs) l) 0| ≤ 2 ^ 41 := within_le (Array.all_eq_true.2 fun j m => decide_eq_true (p1 _ (Array.getElem_mem m))) _
    have s (k) := within_le (of_decide_eq_true o).1 k
    have := abs_le.1 (abs_mul_le r r)
    have := abs_le.1 (abs_mul_le (abs_mul_le (s (64 * KL.flat (tops hs) l + [a, c].getLastD 0)) (s (64 * KL.flat (tops hs) l + [a', c'].getLastD 0)))
      (abs_add_le' ((f l hl a ha c hc).2 a' ha' c' hc') (abs_mul_le (f l hl a ha c hc).1 (f l hl a' ha' c' hc').1)))
    have := abs_le.1 (abs_sum_le (n := 2) fun p m => abs_sum_le (n := 64) fun k m' => abs_mul_le (low ha hc m m') (low ha' hc' m m'))
    rw [restOf, pow_add, sq, abs_le]; split_ifs <;> omega
  obtain ⟨e, he, u⟩ := exists_env (List.Nodup.of_map (·.name) (by rcases hh with rfl | rfl <;> simp)) (all ha hc ha' hc')
  rw [List.map_append] at u
  obtain ⟨rfl, v⟩ := List.append_inj' u (by simp)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at v; obtain ⟨rfl, rfl, rfl, rfl⟩ := v
  have names : ∀ v ∈ hs ++ [pA, cA, pB, cB], v.name ≠ 26 := by rcases hh with rfl | rfl <;> simp
  simp only [Heads.rooms, am, List.map_cons] at h
  have u := room_nonneg (h.of_all (.tail _ (.head _))) names (by dsimp only; omega) he; have v := room_nonneg (h.of_all (.tail _ (.tail _ (.head _)))) names (by dsimp only; omega) he
  simp only [Ex.val_sub, rest_val hh hW y he] at u v; simp [abs_le] at u v
  rw [abs_le] at small; rw [pow_add] at u v ⊢
  omega
theorem heads_fill [Dims] (s : HeadsSem Q key hs K often w) (p0 : Q.reach.size ≠ 0) (hh : hs = [gA, hA] ∨ hs = [hA]) (apart : [key ++ "/root", key ++ "/under", key ++ "/over"].Nodup) :
    Fills (KeyedAt i [key ++ "/root", key ++ "/under", key ++ "/over"]) fun W => Spec.Based (boundData.tail ++ Q.data i key hs) W → W.weights i = w →
    Stored W i key (hs ++ [pA, cA]) K → (Q.rules i key hs K often).Hold W := by
  choose! R p using fun l hl => (within_iff l).1 (s l hl) p0
  let F (e : Env) := restOf Q key hs K often w (hs.map e) (R (hs.map e)) [e pA, e cA] [e pB, e cB]
  have f1 (e e' : Env) (u : ∀ v ∈ hs ++ [pA, cA, pB, cB], e v = e' v) : F e = F e' := by
    simp only [List.forall_mem_append, List.forall_mem_cons] at u; simp only [F, u.2, List.map_congr_left u.1]
  have f2 (e) (he : Ok e) : -2 ^ (Q.bits + 4) ≤ F e ∧ F e < 2 ^ (Q.bits + 4) :=
    (p _ (Ok.tops he _) _ (Nat.lt_succ_of_le (he pA)) _ (Nat.lt_succ_of_le (he cA)) _ (Nat.lt_succ_of_le (he pB)) _ (Nat.lt_succ_of_le (he cB))).2
  have big : (2 : ℤ) ^ (Q.bits + 4) * 2 ≤ 128 ^ ((Q.bits + 5 + 6) / 7) := by
    rw [← pow_succ, show (128 : ℤ) = 2 ^ 7 by norm_num, ← pow_mul]; exact two_pow_le (by omega)
  simp only [List.nodup_cons] at apart
  refine ((Fills.tensor (key ++ "/root") fun l => let v := l.tail.drop hs.length
      (R (l.tail.take hs.length) (v.take 2) (v.drop 2) + 2 ^ Q.bits) / 128 ^ l.headD 0 % 128).appendAt
    ((fill_room (key ++ "/under") (hs ++ [pA, cA, pB, cB]) ((Q.bits + 5 + 6) / 7) (F · + 2 ^ (Q.bits + 4)) (fun e e' u => by rw [f1 e e' u]) fun e he => by have := f2 e he; constructor <;> linarith).appendAt
      (fill_room (key ++ "/over") (hs ++ [pA, cA, pB, cB]) ((Q.bits + 5 + 6) / 7) (2 ^ (Q.bits + 4) - 1 - F ·) (fun e e' u => by rw [f1 e e' u]) fun e he => by have := f2 e he; constructor <;> linarith)
      (List.forall_mem_singleton.2 apart.2.1)) (List.forall_mem_singleton.2 apart.1)).imp fun W ⟨a, b, c⟩ hW z y => ?_
  replace a (l) := a l (abs_le.2 (by dsimp only; omega))
  have rest (e) (he : Ok e) : (Q.rest i key hs K often).val W e = F e := by
    have root {u v u' v'} (h1 : u < 2) (h2 : v < 64) (h3 : u' < 2) (h4 : v' < 64) : rootOf Q W i key (hs.map e) [u, v] [u', v'] = R (hs.map e) [u, v] [u', v'] := by
      have := (p _ (Ok.tops he _) _ h1 _ h2 _ h3 _ h4).1
      simp only [rootOf, a, List.tail_cons, List.headD_cons, List.take_left' (List.length_map e), List.drop_left' (List.length_map e), sum_limbs,
        List.take_left' (show [u, v].length = 2 from rfl), List.drop_left' (show [u, v].length = 2 from rfl)]
      rw [Int.emod_eq_of_lt (by linarith) (by linarith), add_sub_cancel_right]
    rw [rest_val hh hW y he, z]; simp only [F, restOf]
    refine congrArg _ (sum_congr rfl fun j m => sum_congr rfl fun k m' => ?_)
    rw [root (Nat.lt_succ_of_le (he pA)) (Nat.lt_succ_of_le (he cA)) (mem_range.1 m) (mem_range.1 m'), root (Nat.lt_succ_of_le (he pB)) (Nat.lt_succ_of_le (he cB)) (mem_range.1 m) (mem_range.1 m')]
  rw [Heads.rules, if_neg p0]
  refine .all ?_
  simp only [Heads.rooms, am, List.map_cons, List.forall_mem_cons]
  exact ⟨fun e _ => ⟨nofun, nofun, List.forall_mem_singleton.2 (by dsimp only; rw [a]; dsimp only; omega)⟩, b _ fun e he => by simp [rest e he], c _ fun e he => by simp [rest e he], nofun⟩
/-! ## Columns and spreads -/
def ColSem [Dims] (q : Column) (w : String → List ℕ → ℤ) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (tops q.under) → ∀ k, List.Forall₂ (· ≤ ·) k (tops q.lines) → ∑ c ∈ range Dims.width, w q.key (l ++ c :: k) ^ 2 ≤ q.most ^ 2
def SpreadSem [Dims] (q : Spread) (w : String → List ℕ → ℤ) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (tops q.under) → ∀ g ≤ q.half.axis.top, Apart q.code (q.most g) fun j k => w q.key (l ++ [g, j] ++ k)
theorem spread_vals [Dims] {q : Spread} (ok : q.under = [] ∨ q.under = [expert]) (hW : Spec.Based (q.data i) W) (he : Ok e) : let a := gaugeAxis q.code.features; let y j := held i (q.key ++ "/ints_gauge") (each (q.under ++ [q.half.axis, j, a, q.code.column]))
    let Y j a c := W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (q.under.map e ++ [e q.half.axis, j] ++ [a, c]); let G j k := W ⟨.cell, i, q.key ++ "/ints_gram"⟩ (q.under.map e ++ [e q.half.axis, j, k])
    (q.gram i - (y member * y fellow).sums [a, q.code.column]).val W e = G (e member) (e fellow) - ∑ a ∈ range q.code.features, ∑ c ∈ range q.code.columns, Y (e member) a c * Y (e fellow) a c ∧
    (given i (q.key ++ "/spread") (each [q.half.axis]) - (given i (q.key ++ "/off") (each [member, fellow]) * q.gram i * q.gram i).sums [member, fellow]).val W e =
      q.most (e q.half.axis) ^ 2 - ∑ j ∈ range 128, ∑ k ∈ range 128, (if j = k then 0 else G j k) ^ 2 := by
  have z1 : q.code.features - 1 + 1 = q.code.features := q.code.axes.1; have z2 : q.code.columns - 1 + 1 = q.code.columns := q.code.axes.2.1
  have d1 : W _ _ = q.most (e q.half.axis) ^ 2 := hW.data _ (.head _) [e q.half.axis] (.cons (he _) .nil)
  have d2 (j) (_ : j < 128) (k) (_ : k < 128) : W _ _ = if j = k then 0 else 1 := hW.data _ (.tail _ (.head _)) [j, k] (by simp; omega)
  rcases ok with u | u <;> simp [u, Spread.gram, z1, z2, d1, sq] <;> exact sum_congr rfl fun j m => sum_congr rfl fun k m' => by rw [d2 j (mem_range.1 m) k (mem_range.1 m')]; simp
theorem spread_holds [Dims] {q : Spread} (u : q.under = [] ∨ q.under = [expert]) (c : ∀ g ≤ q.half.axis.top, q.most g ^ 2 < 2 ^ 119) (hW : Spec.Based (q.data i) W) (h : (q.rules i).Hold W) {l g} (hl : List.Forall₂ (· ≤ ·) l (tops q.under)) (hg : g ≤ q.half.axis.top) (y : ∀ j < 128, ∀ a < q.code.features, ∀ c < q.code.columns,
    let x := W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (l ++ [g, j] ++ [a, c]); x = gauged q.code.gauge (fun k => W.weights i q.key (l ++ [g, j] ++ k)) a c ∧ |x| ≤ 960 * 128) :
    Apart q.code (q.most g) fun j k => W.weights i q.key (l ++ [g, j] ++ k) := by
  have z := q.code.axes; have := Dims.sizes.1
  have n : q.limbs ≤ 17 := by
    have := foldl_max (P := (· ^ 2 < 2 ^ 119)) (l := (List.range q.half.groups.size).map q.most) (a := 0) (by norm_num) (List.forall_mem_map.2 fun g m => c g (by simp at m ⊢; omega))
    have := Nat.size_le.2 ((Int.toNat_lt (sq_nonneg _)).2 (this.trans_eq (show _ = ((2 ^ 119 : ℕ) : ℤ) by norm_num)))
    unfold Spread.limbs; omega
  have env (j) (_ : j < 128) (k) (_ : k < 128) : ∃ e, Ok e ∧ q.under.map e = l ∧ [q.half.axis, member, fellow].map e = [g, j, k] :=
    (exists_env (vs := q.under ++ [q.half.axis, member, fellow]) (l := l ++ [g, j, k]) (.of_map (·.name) (by rcases u with u | u <;> simp [u])) (by rw [tops, List.map_append]; exact List.rel_append hl (.cons hg (by simp; omega)))).imp
      fun e v => ⟨v.1, List.append_inj' (List.map_append ▸ v.2) rfl⟩
  have G (j) (hj : j < 128) (k) (hk : k < 128) : let x := gramOf q.code (fun j k => W.weights i q.key (l ++ [g, j] ++ k)) j k; W ⟨.cell, i, q.key ++ "/ints_gram"⟩ (l ++ [g, j, k]) = x ∧ |if j = k then 0 else x| ≤ 2 ^ 49 := by
    obtain ⟨e, he, rfl, ⟨⟩⟩ := env j hj k hk
    have r := (spread_vals u hW he).1 ▸ (h.of_all (.head _) e he).zero _ (.head _)
    have b := (abs_sum_le (A := 8192 * (960 * 128 * (960 * 128))) fun a m => (abs_sum_le fun c m' => abs_mul_le (y _ hj a m c m').2 (y _ hk a m c m').2).trans (by omega)).trans (show _ ≤ 2 ^ 49 by omega)
    rw [sum_congr rfl fun a m => sum_congr rfl fun c m' => congrArg₂ _ (y _ hj a (mem_range.1 m) c (mem_range.1 m')).1 (y _ hk a (mem_range.1 m) c (mem_range.1 m')).1] at r b
    exact ⟨eq_of_small r (hW.small ..) (b.trans (by norm_num)), by split_ifs; exacts [by simp, b]⟩
  obtain ⟨e, he, rfl, v⟩ := env 0 (by omega) 0 (by omega); obtain rfl := (List.cons.inj v).1
  have b := abs_le.1 (abs_sum_le fun j m => abs_sum_le fun k m' => abs_mul_le (G j m k m').2 (G j m k m').2)
  have := c _ hg; have := sq_nonneg (q.most (e q.half.axis))
  have := room_nonneg (h.of_all (.tail _ (.head _))) (by rcases u with u | u <;> simp [u]) n he
  rw [(spread_vals u hW he).2, sum_congr rfl fun j m => sum_congr rfl fun k m' => congrArg (ite _ _ · ^ 2) (G j (mem_range.1 m) k (mem_range.1 m')).1] at this
  simp only [Apart, sq, abs_le] at *
  omega
theorem column_holds [Dims] {q : Column} (o : (q.under ++ q.lines).Nodup ∧ ∀ v ∈ q.under ++ q.lines, v.name ≠ 26 ∧ v.name ≠ 6) (u : q.most ≠ 0) (h : ((q.room i).rules i).Hold W) {bits} (hb : bits ≤ 16)
    (y : (ranged q.key (q.under ++ channel :: q.lines) bits).Holds (W.weights i)) : ColSem q (W.weights i) := fun l hl k hk => by
  have y (c) (m : c < Dims.width) : |W.weights i q.key (l ++ c :: k)| ≤ 2 ^ (bits - 1) := ranged_abs y (by rw [tops, List.map_append]; exact List.rel_append hl (.cons (Nat.le_sub_one_of_lt m) hk))
  by_cases big : q.most ^ 2 < 2 ^ 119
  · have := (Column.holds (fun _ => ⟨decide_eq_true ⟨o, ?_, ?_⟩, h⟩) hl hk hb y).2
    · rwa [longest, if_neg u] at this
    · have := Nat.size_le.2 big; simp only [Column.room]; omega
    · have : q.most ^ 2 < 128 ^ (((q.most ^ 2).size + 6) / 7) := (Nat.lt_size_self _).trans_le (by rw [show 128 = 2 ^ 7 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
      exact_mod_cast this
  · replace y (c m) := (y c m).trans (two_pow_le (m := 15) (by omega))
    have := abs_le.1 (abs_sum_le fun c m => abs_mul_le (y c m) (y c m))
    have := Dims.sizes.1; zify at big; simp only [sq] at big ⊢; omega
theorem spread_fill [Dims] {q : Spread} (ok : q.ok) (s : SpreadSem q w) : Fills (KeyedAt i [q.key ++ "/ints_gram", q.key ++ "/limbs1"]) fun W => Spec.Based (q.data i) W → W.weights i = w →
    Stored W i q.key (q.under ++ [q.half.axis, member]) q.code → (q.rules i).Hold W := by
  let G (l : List ℕ) (g j k : ℕ) := gramOf q.code (fun j k => w q.key (l ++ [g, j] ++ k)) j k
  refine ((Fills.tensor (q.key ++ "/ints_gram") fun l => let v := l.drop q.under.length; G (l.take q.under.length) (v.getD 0 0) (v.getD 1 0) (v.getD 2 0)).appendAt
    (fill_room (q.key ++ "/limbs1") (q.under ++ [q.half.axis]) q.limbs (fun e => q.most (e q.half.axis) ^ 2 - ∑ j ∈ range 128, ∑ k ∈ range 128, (if j = k then 0 else G (q.under.map e) (e q.half.axis) j k) ^ 2)
      (fun _ _ u => by simp only [List.forall_mem_append, List.forall_mem_cons] at u; rw [u.2.1, List.map_congr_left u.1])
      fun e he => ⟨sub_nonneg.2 (s _ (Ok.tops he _) _ (he _)), (sub_le_self _ (by positivity)).trans_lt ((of_decide_eq_true ok).2.2 _ (he _))⟩) (by simp)).imp fun W ⟨a, b⟩ hW u y => ?_
  subst u
  have z := q.code.axes; have := Dims.sizes.1
  have key {e} (he : Ok e) (j) (hj : j < 128) (k) (hk : k < 128) : W ⟨.cell, i, q.key ++ "/ints_gram"⟩ (q.under.map e ++ [e q.half.axis, j, k]) = G (q.under.map e) (e q.half.axis) j k ∧
      ∑ a ∈ range q.code.features, ∑ c ∈ range q.code.columns, W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (q.under.map e ++ [e q.half.axis, j] ++ [a, c]) *
        W ⟨.cell, i, q.key ++ "/ints_gauge"⟩ (q.under.map e ++ [e q.half.axis, k] ++ [a, c]) = G (q.under.map e) (e q.half.axis) j k := by
    have y (j) (hj : j < 128) := y (q.under.map e ++ [e q.half.axis, j]) (by rw [tops, List.map_append]; exact List.rel_append (Ok.tops he _) (.cons (he _) (by simp; omega)))
    have bd := (abs_sum_le (A := 8192 * (960 * 128 * (960 * 128))) fun a m => (abs_sum_le fun c m' => abs_mul_le (y _ hj a m c m').2 (y _ hk a m c m').2).trans (by omega)).trans (show _ ≤ 2 ^ 49 by omega)
    have eq : _ = G (q.under.map e) (e q.half.axis) j k := sum_congr rfl fun a m => sum_congr rfl fun c m' => congrArg₂ (· * ·) (y _ hj a (mem_range.1 m) c (mem_range.1 m')).1 (y _ hk a (mem_range.1 m) c (mem_range.1 m')).1
    rw [eq] at bd
    have := a (q.under.map e ++ [e q.half.axis, j, k])
    simp only [List.take_left' (List.length_map e), List.drop_left' (List.length_map e), List.getD_cons_zero, List.getD_cons_succ] at this
    exact ⟨this (bd.trans (by norm_num)), eq⟩
  refine .all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩, List.forall_mem_singleton.2 (b _ fun e he => ?_)⟩)
  · have k := key he _ (Nat.lt_succ_of_le (he member)) _ (Nat.lt_succ_of_le (he fellow))
    exact (Spread.vals ok hW he).1 ▸ dvd_eq (k.1.trans k.2.symm)
  · rw [(Spread.vals ok hW he).2]
    exact congrArg _ (sum_congr rfl fun j m => sum_congr rfl fun k m' => congrArg (ite _ _ · ^ 2) (key he j (mem_range.1 m) k (mem_range.1 m')).1)
/-! ## The head -/
theorem word_size [D : Dims] : word.top + 1 = Dims.lines := Nat.sub_add_cancel (by have := D.fit; omega)
theorem word_lt [Dims] (he : Ok e) : e word < Dims.lines := (Nat.lt_succ_of_le (he _)).trans_eq word_size
def headLine (S : Settings) (T : Tensors) (v : ℕ) (k : List ℕ) : ℤ := T 0 "head/lines" [v, S.code.columns * k.getD 0 0 + k.getD 1 0]
def HeadSem (S : Settings) (T : Tensors) : Prop := ∀ v < Dims.lines, (∀ j < S.code.features, ∀ c < S.code.columns, -128 ≤ T 0 "head/lines" [v, S.code.columns * j + c] ∧ T 0 "head/lines" [v, S.code.columns * j + c] ≤ 127) ∧
  Capped S.code.gauge S.code.columns S.headCap (headLine S T v)
theorem head_of {D} (hW : Spec.Based D W) (H : (Ten.head S).Hold W) : HeadSem S W.weights := by
  have z := S.code.axes; have z' := S.code.sizes
  have R (v) (hv : v < Dims.lines) (j) (hj : j < S.code.features) (c) (hc : c < S.code.columns) : -128 ≤ W.weights 0 "head/lines" [v, S.code.columns * j + c] ∧ W.weights 0 "head/lines" [v, S.code.columns * j + c] ≤ 127 := by
    have := (H.of_all (.head _) _ (((ok_zero.update (v := word) (i := v) (by simp; omega)).update (v := S.code.axis) (i := j) (by omega)).update (v := S.code.column) (i := c) (by omega))).within _ (.head _)
    simpa [World.weights, -Coding.column_top, z.2.1] using this
  intro v hv
  refine ⟨R v hv, ?_⟩
  let V := update W ⟨.weight, 0, "head/lines"⟩ fun l => W.weights 0 "head/lines" [l.getD 0 0, S.code.columns * l.getD 1 0 + l.getD 2 0]
  have c := cap_holds (W := V) (i := 0) (D := []) (q := ⟨"head/lines", [word], S.code.gauge, S.code.column, S.headCap⟩) (cap_ok (by simp) (by simp)) (Coding.cap_nonneg ..)
    ⟨fun n l => by by_cases q : n = ⟨.weight, 0, "head/lines"⟩ <;> simp [V, q, World.weights, hW.small], nofun⟩ (.all (by
      simp only [List.forall_mem_cons, z'.1]
      refine ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩, (H.of_all (.tail _ (.head _))).congr rfl fun n m => update_of_ne (by rintro rfl; simp [Rules.names, room, Ex.upTo, Ex.total, List.range_succ, Ex.names, held] at m) .., nofun⟩
      have a : e (gaugeAxis S.code.features) < S.code.features := by have := he (gaugeAxis S.code.features); simp at this; omega
      convert (H.of_all (.head _) e he).zero _ (.head _) using 1
      simp +contextual [V, World.weights, a, -Coding.axis_top, -Coding.column_top, z.1, z.2.1]))
    (fun l hl j hj c hc => by
      match l, hl with
      | [u], .cons hu .nil =>
        have := R u (by simp at hu; omega) j (by simp only at hj; omega) c (by simp only at hc; omega)
        simp [V, World.weights, abs_le] at this ⊢; omega) [v] (by simp; omega)
  simp only [z.2.1] at c
  rwa [show (fun k => World.weights V 0 "head/lines" ([v] ++ k)) = headLine S W.weights v by funext k; simp [V, headLine, World.weights]] at c
theorem head_fill (p : S.headCap < 128 ^ 6) (s : HeadSem S T) : Fills (KeyedAt 0 ["head/lines/ints_gauge", "head/lines/limbs0"]) fun U => U.weights = T → (Ten.head S).Hold U := by
  have z := S.code.axes; have z' := S.code.sizes
  have z1 : S.code.features - 1 + 1 = S.code.features := z.1; have z2 : S.code.columns - 1 + 1 = S.code.columns := z.2.1
  refine ((Fills.tensor "head/lines/ints_gauge" fun l => gauged S.code.gauge (headLine S T (l.getD 0 0)) (l.getD 1 0) (l.getD 2 0)).appendAt
    (fill_room "head/lines/limbs0" [word] 6 (fun e => S.headCap - ∑ a ∈ range S.code.gauge.length, ∑ c ∈ range S.code.columns, gauged S.code.gauge (headLine S T (e word)) a c ^ 2)
      (fun _ _ u => by rw [u _ (.head _)]) fun e he => ⟨sub_nonneg.2 (s _ (word_lt he)).2, (sub_le_self _ (by positivity)).trans_lt p⟩)).imp fun U ⟨a, c⟩ u => ?_
  have G : ∀ a < S.code.features, ∀ j < S.code.gauge.length, |(S.code.gauge.getD a []).getD j 0| ≤ 320 := by cases S.code <;> decide
  have y {e} (he : Ok e) (x) (m : x < S.code.features) (k) (m' : k < S.code.columns) : U ⟨.cell, 0, "head/lines/ints_gauge"⟩ [e word, x, k] = gauged S.code.gauge (headLine S T (e word)) x k :=
    a [e word, x, k] ((abs_sum_le fun j hj => abs_mul_le (B := 128) (G x m j hj) (abs_le.2 (by
      have := (s _ (word_lt he)).1 j (by omega) k m'; simp only [headLine, List.getD_cons_zero, List.getD_cons_succ]; omega))).trans (by omega))
  subst u
  refine .all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, List.forall_mem_singleton.2 ?_⟩, List.forall_mem_singleton.2 (c _ fun e he => ?_)⟩)
  · have ha : e (gaugeAxis S.code.features) < S.code.features := by have := he (gaugeAxis S.code.features); simp at this; omega
    have := y he _ ha _ ((Nat.lt_add_one_of_le (he S.code.column)).trans_eq z.2.1)
    simp +contextual [this, gauged, headLine, z'.1, World.weights, ha, -Coding.axis_top, -Coding.column_top, z.1, z.2.1]
  · have := (s _ (word_lt he)).1 _ ((Nat.lt_add_one_of_le (he S.code.axis)).trans_eq z.1) _ ((Nat.lt_add_one_of_le (he S.code.column)).trans_eq z.2.1)
    simpa [World.weights, -Coding.column_top, z.2.1] using this
  · simp [z1, z2, z'.1]
    exact sum_congr rfl fun x m => sum_congr rfl fun k m' => by rw [y he x (mem_range.1 m) k (mem_range.1 m'), sq]
/-! ## Strays -/
theorem straight_iff [Dims] (τ : ℕ) (u : List ℕ → ℤ) : Conditions.IsStraight K τ (fun j c => u [j, c]) ↔
    ∀ r < K.bars.length, ∑ c ∈ range K.columns, across K (gauged K.gauge u · c) r ^ 2 ≤ (4096 * K.columns * (K.bars.getD r 0 * τ ^ 2) : ℕ) := by
  have k {m : ℕ} {f g : ℕ → ℤ} {b : ℤ} {b' : ℕ} (e : ∀ c, g c = 64 * f c) (z : b = b') :
      ∑ c ∈ range m, f c ^ 2 ≤ m * b * τ ^ 2 ↔ ∑ c ∈ range m, g c ^ 2 ≤ (4096 * m * (b' * τ ^ 2) : ℕ) := by
    simp only [e, mul_pow, ← mul_sum, z]; push_cast; constructor <;> intro <;> linarith
  unfold Conditions.IsStraight
  cases K <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Coding.bars, List.length_cons, List.length_nil, Nat.forall_lt_succ_left', Nat.not_lt_zero,
    Nat.add_lt_add_iff_right]
  all_goals (try refine and_congr ?_ ?_) <;> exact k (fun c => by simp [across, gauged, ← (gauge_eq _).1, gaugeOf, Coding.parts, sum_range_succ]; ring) rfl
def Strays (S : Settings) (T : Tensors) : Prop := ∀ i ≤ S.layers.size, ∀ x ∈ coded S i, ∀ l, List.Forall₂ (· ≤ ·) l (tops x.2.1) →
  Conditions.IsStraight x.2.2.1 (if i = 0 then 2 else 1) fun j c => lineAt S T i x.1 l [j, c]
theorem times_eq {x} (m : x ∈ coded S i) : x.2.2.2 = (if i = 0 then 2 else 1) ^ 2 := by
  unfold coded at m; split_ifs at m ⊢; exacts [by rw [List.mem_singleton.1 m]; rfl, by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl]
theorem strays_of (ok : S.ok) (F : (body S).Format T) : Strays S T := fun i hi x m l hl => by
  obtain ⟨W, hW, rfl, H⟩ := F
  have B : (Rules.all (bounding S)).Hold W := (once_iff.1 H).1
  obtain ⟨e, he, rfl⟩ := exists_env (stored ok hW B hi x m).1.1 hl
  have t := times_eq m
  refine (straight_iff ..).2 fun r hr => ?_
  have len : r < (strayRooms i x.1 x.2.1 x.2.2.1 x.2.2.2).length := by simpa [strayRooms] using hr
  obtain ⟨a, n, v⟩ := stray_val ok hW B hi m hr len; have k := List.getElem_mem len; generalize (strayRooms ..)[r] = q at *
  have few : 4096 * x.2.2.1.columns * (x.2.2.1.bars.getD r 0 * x.2.2.2) < 2 ^ 40 := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (x.2.2.1.axes.2.2.2.2.2.1.trans Dims.sizes.1.2.1))).trans_lt (by rw [t]; clear n v len; revert r; split_ifs <;> cases x.2.2.1 <;> decide)
  have R : (q.rules i).Hold W := (once_iff.1 H).2 i (by omega) q (List.mem_flatMap.2 ⟨x, m, k⟩)
  have := room_nonneg R (fun u j => ((stored ok hW B hi x m).1.2 u (a ▸ j)).1) (by have := Nat.size_le.2 few; omega) he
  have p : (0 : ℤ) ≤ _ := sum_nonneg fun c (_ : c ∈ range x.2.2.1.columns) => sq_nonneg (across x.2.2.1 (gauged x.2.2.1.gauge (lineAt S W.weights i x.1 (x.2.1.map e)) · c) r)
  rw [(v e he).1] at this; rw [← t]; have := (v e he).2; rw [abs_le] at *; omega
/-! ## All rules -/
structure LayerSem (S : Settings) (i : ℕ) (w : String → List ℕ → ℤ) : Prop where
  ranges : ∀ r ∈ ranges S i, r.Holds w
  caps : ∀ q ∈ caps S i, q.Holds w
  shorts : ∀ q ∈ shorts S i, q.Holds w
  q : HeadsSem (S.block i).q "q" [gA, hA] S.code (S.often i) w
  k : HeadsSem (S.block i).k "k" [hA] S.code (S.often i) w
  columns : ∀ q ∈ columns S i, ColSem q w
  spreads : ∀ q ∈ spreads S i, SpreadSem q w
/-- What keeps the rules from wrapping, beside Settings.ok. -/
def Modest (S : Settings) : Prop := ∀ i < S.layers.size, (∀ Q ∈ [(S.block (i + 1)).q, (S.block (i + 1)).k], ∀ r ∈ Q.reach, |r| ≤ 2 ^ 41) ∧
  ∀ q ∈ spreads S (i + 1), ∀ g ≤ q.half.axis.top, q.most g ^ 2 < 2 ^ 119
theorem modest_of (full : S.full) : Modest S := fun i hi => by
  obtain ⟨⟨pq, pk, -, ps⟩, -⟩ := (of_decide_eq_true (S.passes_of full)).2.2 i hi
  have k {Q : Heads} {i key hs K x} (p : Q.passes i key hs K x) : ∀ r ∈ Q.reach, |r| ≤ 2 ^ 41 :=
    fun r m => of_decide_eq_true (Array.all_eq_true'.1 (of_decide_eq_true p).2.1 r m)
  refine ⟨List.forall_mem_cons.2 ⟨k pq, List.forall_mem_singleton.2 (k pk)⟩, fun q m g hg => ?_⟩
  obtain ⟨-, n, c⟩ := of_decide_eq_true (ps q m)
  exact (c g hg).trans_le ((pow_le_pow_right₀ (by omega) n).trans_eq (by norm_num))
theorem sem_of (ok : S.ok) (p : Modest S) (F : (body S).Format T) : HeadSem S T ∧ ∀ i < S.layers.size, LayerSem S (i + 1) (T (i + 1)) := by
  have Sh (i hi) := shorts_hold (i := i) ok F hi
  obtain ⟨W, hW, rfl, H⟩ := F
  refine ⟨head_of hW (H.of_all (.head _)), fun i hi => ?_⟩
  obtain ⟨pr, ps⟩ := p i hi
  have c := caps_shape (S := S) (i := i + 1)
  have N := ((once_iff.1 H).1.of_all (.tail _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))).of_all (.tail _ (.head _))
  have k := S.block_ok ok hi; have H := once_at H hi; have R := ranges_hold k hW H; have k' := (of_decide_eq_true k).2.2.1; have k := (of_decide_eq_true k).1; have z := S.code.axes
  have C (q m) := cap_holds (c q m).1 (c q m).2.1 hW (cap_rules H m) (Cap.bytes (c q m).2.2 R)
  have y (q) (m : q ∈ caps S (i + 1)) {l a d} (hl x x') := cap_stored (c q m).1 hW (cap_rules H m) (Cap.bytes (c q m).2.2 R) (l := l) hl (a := a) (c := d) x x'
  have d {D} (m : D ⊆ _) : Spec.Based (boundData.tail ++ D) W := hW.mono (List.append_subset.2 ⟨List.subset_append_left .., fun _ x => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_append_left _ (m x)⟩)⟩)
  have B : |(S.sum : ℤ)| ≤ 2 ^ 28 := by have := (of_decide_eq_true ok).1; rw [abs_le]; omega
  have cap : S.cap (i + 1) ≤ 2 ^ 82 := (Int.ediv_le_self _ (sq_nonneg _)).trans (by
    have := abs_mul_le B ((abs_of_pos (two_pow_pos (S.code.bits - 1))).trans_le (two_pow_le (m := 13) (by omega)))
    exact (sq _).trans_le ((abs_le.1 (abs_mul_le this this)).2.trans_eq (by norm_num)))
  have inn {key hs} (m : (⟨key, hs ++ [pA, cA], S.code.gauge, S.code.column, S.cap (i + 1)⟩ : Cap) ∈ caps S (i + 1)) {l} (hl : List.Forall₂ (· ≤ ·) l (tops hs)) {a c} (ha : a < 2) (hc : c < 64) :
      codedInner S.code (fun k => W.weights (i + 1) key (l ++ k)) [a, c] [a, c] ≤ S.cap (i + 1) := by
    have := C _ m (l ++ [a, c]) (by rw [tops, List.map_append]; exact List.rel_append hl (by simp; omega))
    simpa only [Capped, inner_eq, sq, z.2.1, S.code.sizes.1, List.append_assoc] using this
  refine ⟨R, C, Sh i hi,
    heads_of k.1 (pr _ (.head _)) (.inl rfl) (d (List.subset_append_left ..)) (H.of_all (by simp))
      (fun l hl a ha c hc => ⟨by simp [firstOf], fun _ h1 _ h2 => often_inner B cap (inn (.head _) hl ha hc) (inn (.head _) hl h1 h2)⟩) (fun _ l _ _ _ _ => y _ (.head _) l (by simp only; omega) (by simp only; omega)),
    heads_of k.2.1 (pr _ (.tail _ (.head _))) (.inr rfl) (d (List.subset_append_right ..)) (H.of_all (by simp))
      (fun l hl a ha c hc => ⟨?_, fun _ h1 _ h2 => often_inner B cap (inn (.tail _ (.head _)) hl ha hc) (inn (.tail _ (.head _)) hl h1 h2)⟩) (fun _ l _ _ _ _ => y _ (.tail _ (.head _)) l (by simp only; omega) (by simp only; omega)), fun q m => ?_, fun q m l hl g hg => ?_⟩
  · rw [firstOf, if_pos rfl]
    exact ranged_abs (R (ranged "first_k" [hA, pA, cA] 23) (by simp [Ten.ranges])) (List.rel_append hl (show List.Forall₂ (· ≤ ·) [a, c] (tops [pA, cA]) by simp; omega))
  · have h := N.of_all (List.mem_append_left _ (List.mem_map_of_mem m))
    obtain ⟨m, u⟩ := List.mem_filter.1 m; replace u : q.most ≠ 0 := of_decide_eq_true u
    rcases List.mem_cons.1 m with rfl | m
    · exact column_holds ⟨.of_map (·.name) (by simp), by simp⟩ u h k.2.2.2.2.2.2 (R _ (by simp [Ten.ranges]))
    · obtain ⟨q, mq, rfl⟩ := List.mem_map.1 m
      exact column_holds (by rcases halves_is mq with e | e <;> exact ⟨.of_map (·.name) (by simp [e]), by simp [e]⟩) u h (of_decide_eq_true (k' q mq)).2.2.1
        (R _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, mq, .head _⟩)))
  · have z := q.code.axes; have := Dims.sizes.1
    refine spread_holds ?_ (ps q m) (spread_data hW hi m) (N.of_all (List.mem_append_right _ (List.mem_map_of_mem m))) hl hg fun j _ _ _ _ _ =>
      y _ (spread_cap m) (by rw [tops, List.map_append]; exact List.rel_append hl (.cons hg (by simp; omega))) (by simp only; omega) (by simp only; omega)
    obtain ⟨x, a, k⟩ := List.mem_flatMap.1 m; obtain ⟨y, -, rfl⟩ := List.mem_map.1 k
    rcases halves_is (List.mem_filter.1 a).1 with e | e <;> simp [e]
theorem of_sem (ok : S.ok) (full : S.full) (tiny : ∀ i k l, 2 * |T i k l| < prime) (top : HeadSem S T) (h : ∀ i < S.layers.size, LayerSem S (i + 1) (T (i + 1))) (str : Strays S T) : (body S).Format T := by
  obtain ⟨⟨one, only⟩, kinds, p⟩ := of_decide_eq_true (S.plain_of full); obtain ⟨only, rooms⟩ := of_decide_eq_true only
  have passing : S.passes := by unfold Settings.full at full; exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 full).1).1
  obtain ⟨-, cap, q⟩ := of_decide_eq_true passing
  have R (j hj) := (h j hj).ranges
  have small {Q : Heads} {i key hs n} (o : Q.ok) (a : Q.passes i key hs S.code (S.often i)) (b : Q.plain n) : ∀ x ∈ Q.data i key hs, ∀ l, |x.2.2 l| ≤ 2 ^ 126 :=
    List.forall_mem_cons.2 ⟨fun l => (within_le (of_decide_eq_true o).1 _).trans (by norm_num), List.forall_mem_singleton.2 fun l => by
      have := within_le (of_decide_eq_true a).2.1 (KL.flat (tops hs) l); have := abs_le.1 (abs_mul_le this this); have := two_pow_pos (Q.bits + 4)
      have := two_pow_le (Nat.add_le_add_right (of_decide_eq_true b).1 4); simp only [sq, abs_le]; omega⟩
  obtain ⟨V, b, hV⟩ := based (W := ofWeights T) (fun _ _ => tiny ..) kinds one (List.forall_mem_append.2 ⟨List.forall_mem_singleton.2 fun l => by dsimp only; split_ifs <;> simp, List.forall_mem_flatMap.2 fun j m =>
    have hj := List.mem_range.1 m; have o := (of_decide_eq_true (S.block_ok ok hj)).1; List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨small o.1 (q j hj).1.1 (p j hj).1, small o.2.1 (q j hj).1.2.1 (p j hj).2.1⟩,
      List.forall_mem_flatMap.2 fun x m => x.small ((q j hj).1.2.2.2 x m)⟩⟩)
  have first := head_fill cap top
  have later (j) : Fills (KeyedAt (j + 1) (adviceKeys S (j + 1))) fun U => j < S.layers.size → Spec.Based (onceData S) U → U.weights = T → (Rules.all [onceAt S (j + 1), narrower S (j + 1)]).Hold U := by
    by_cases hj : j < S.layers.size; swap; · exact .none fun _ x => absurd x hj
    obtain ⟨p1, p2, n1, p3⟩ := p j hj; have n0 := n1.of_append_right; have c := (q j hj).2.1; have nd := n0.of_append_right
    have sh (x) (m : x ∈ shorts S (j + 1)) : Fills (KeyedAt (j + 1) [x.key ++ "/limbs0"]) fun U => U.weights = T → (x.rules (j + 1)).Hold U :=
      have o := (of_decide_eq_true ok).2.2.2.2.2.2 j hj |>.1 x m; have ⟨_, y, _⟩ := of_decide_eq_true o
      (fill_room _ x.lines x.limbs (fun e => x.cap - ∑ c ∈ range Dims.width, T (j + 1) x.key (x.lines.map e ++ [c]) ^ 2) (fun _ _ u => by rw [List.map_congr_left u])
        fun e he => ⟨sub_nonneg.2 ((h j hj).shorts x m _ (Ok.tops he _)), (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans_lt y.2.1⟩).imp fun U a u => a _ fun e _ => by rw [Ex.val_sub, Short.squares o, u, Ex.val_num]
    have co (x) (m : x ∈ columns S (j + 1)) : Fills (KeyedAt (j + 1) [x.key ++ "/limbs0"]) fun U => U.weights = T → ((x.room (j + 1)).rules (j + 1)).Hold U :=
      have o := (q j hj).1.2.2.1 x m
      (fill_room _ (x.under ++ x.lines) _ (fun e => x.most ^ 2 - ∑ c ∈ range Dims.width, T (j + 1) x.key (x.under.map e ++ c :: x.lines.map e) ^ 2)
        (fun _ _ u => by rw [List.forall_mem_append] at u; rw [List.map_congr_left u.1, List.map_congr_left u.2])
        fun e he => ⟨sub_nonneg.2 ((h j hj).columns x m _ (Ok.tops he _) _ (Ok.tops he _)), (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans_lt (of_decide_eq_true o).2.2⟩).imp fun U a u => a _ fun e _ => by rw [Column.val o, u]
    refine (((Fills.list co n1.of_append_left.of_append_left).appendAt (Fills.list (fun x m => spread_fill ((q j hj).1.2.2.2 x m) ((h j hj).spreads x m)) n1.of_append_left.of_append_right)
      fun _ x y => List.disjoint_of_nodup_append n1.of_append_left x y).appendAt ((Fills.list sh n0.of_append_left).appendAt ((Fills.list (fun r m => Range.fill (R j hj r m) (p3 r m).2) nd.of_append_left).appendAt ((Fills.list (fun x m => Cap.fill (c x m).1
      ((h j hj).caps x m) (Cap.bytes (c x m).2 (R j hj))) nd.of_append_right.of_append_left).appendAt
      ((heads_fill (key := "q") (h j hj).q (of_decide_eq_true (q j hj).1.1).1 (.inl rfl) (by decide)).appendAt (heads_fill (key := "k") (h j hj).k (of_decide_eq_true (q j hj).1.2.1).1 (.inr rfl) (by decide)))
      fun _ x y => List.disjoint_of_nodup_append nd.of_append_right x y) fun _ x y => List.disjoint_of_nodup_append nd x y) fun _ x y => List.disjoint_of_nodup_append n0 x y) fun _ x y => List.disjoint_of_nodup_append n1 x y).imp fun U ⟨⟨b0, b1⟩, a0, a1, a2, a3, a4⟩ _ d u => ?_
    have f : U.weights (j + 1) = T (j + 1) := by rw [u]
    have y (key us) {K : Coding} {cap} (m : (⟨key, us, K.gauge, K.column, cap⟩ : Cap) ∈ caps S (j + 1)) : Stored U (j + 1) key us K := fun l hl x hx k hk =>
      Cap.stored (c _ m).1 d (a2 _ m f) (Cap.bytes (c _ m).2 (u ▸ R j hj)) hl (K.sizes.1 ▸ hx) (Nat.le_sub_one_of_lt hk)
    have sub {E : Data} (m : E ⊆ _) : Spec.Based (boundData.tail ++ E) U := d.mono (List.append_subset.2 ⟨List.subset_append_left .., fun x k => List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_append_left _ (m k)⟩)⟩)
    refine .all (List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 (.all (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun r m => b0 r m u, List.forall_mem_map.2 fun r m => b1 r m (spread_data d hj m) f (y _ _ (spread_cap m))⟩))⟩)
    exact .all (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun r m => a1 r m f, List.forall_mem_map.2 fun r m => a2 r m f⟩,
      List.forall_mem_cons.2 ⟨a3 (sub (List.subset_append_left ..)) f (y _ _ (.head _)), List.forall_mem_cons.2 ⟨a4 (sub (List.subset_append_right ..)) f (y _ _ (.tail _ (.head _))), List.forall_mem_map.2 fun r m => a0 r m u⟩⟩⟩)
  obtain ⟨f, hf⟩ := (first.and (Fills.all later fun _ _ _ a b => Nat.succ.inj (a.1.symm.trans b.1)) fun _ a ⟨_, b⟩ => nomatch a.1.symm.trans b.1).world (D := onceData S)
    (by rintro x m (a | ⟨_, a⟩) <;> exact nomatch (kinds x m).symm.trans a.2.1)
  obtain ⟨b, ⟨a, a'⟩, same, -⟩ := hf V b
  replace hV : (f V).weights = T := (funext₂ fun i key => same _ (by simp [KeyedAt, Keyed])).trans hV
  have H : (Rules.all (bounding S)).Hold (f V) := .all (List.forall_mem_cons.2 ⟨a hV, List.forall_mem_map.2 fun j m => a' j (List.mem_range.1 m) b hV⟩)
  obtain ⟨U, u, same, more⟩ := more_rooms b (fun x m k => nomatch (kinds x m).symm.trans k) (qs := strays S) (n := S.layers.size + 1) (keys := strayKeys) rooms fun i hi q m e he => by
    obtain ⟨x, mx, k⟩ := List.mem_flatMap.1 m; obtain ⟨r, len, rfl⟩ := List.getElem_of_mem k; clear m
    have hr : r < x.2.2.1.bars.length := by simpa [strayRooms] using len
    obtain ⟨-, n, v⟩ := stray_val ok b H (Nat.le_of_lt_succ hi) mx hr len
    have z := (straight_iff ..).1 (str i (Nat.le_of_lt_succ hi) x mx _ (Ok.tops he _)) r hr
    rw [(v e he).1, n, hV]; rw [← times_eq mx] at z
    refine ⟨sub_nonneg.2 z, (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans_lt ?_⟩
    generalize 4096 * _ * _ = y
    exact_mod_cast y.lt_size_self.trans_le (by rw [show 128 = 2 ^ 7 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
  exact ⟨U, u, hV ▸ funext₂ fun _ _ => same _ (nomatch ·.1), once_iff.2 ⟨Rules.Hold.alike (p := fun n => ¬(n.kind = .cell ∧ n.key ∈ strayKeys)) (fun n k => same n fun z => of_decide_eq_true k z) only H, more⟩⟩
end KL.Ten.Allowed
