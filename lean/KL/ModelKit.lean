-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelKit.lean: values of the ends' tensors. -/
import KL.ModelRules
namespace KL.Ends.Model
open Finset Function Spec
variable {S : Model} {W : World} {e : Env} {c s t j : ℕ} {K : ℕ × ℕ × ℕ}

def planes (W : World) (n : Nm) (l : List ℕ) (k : ℕ) : ℤ := W n (k :: l)
@[simp] theorem bits_eq (T : Cell) : T.bits W e = planes W T.table (vals e T.ixs) := rfl
theorem all_at {l : List Rules} : (Rules.all l).At W e ↔ ∀ R ∈ l, R.At W e := ⟨fun h _ m => h.of_all m, fun h =>
  ⟨fun a ha => let ⟨R, m, g⟩ := List.mem_flatMap.1 ha; (h R m).zero a g, fun a ha => let ⟨R, m, g⟩ := List.mem_flatMap.1 ha; (h R m).bits a g,
    fun a ha => let ⟨R, m, g⟩ := List.mem_flatMap.1 ha; (h R m).within a g⟩⟩
theorem at_iff {z b} : Rules.At ⟨z, b, []⟩ W e ↔ (∀ a ∈ z, prime ∣ a.val W e) ∧ ∀ q ∈ b, Bits (q.1.bits W e) q.2 := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2, nofun⟩⟩
theorem lay_at {T n a} : (lay T n a).At W e ↔ prime ∣ spell (T.bits W e) 0 n - a.val W e ∧ Bits (T.bits W e) n := by simp [lay, at_iff]
theorem both_small {x y : ℤ} (h : prime ∣ x - y) (hx : 2 * |x| < prime) (hy : 2 * |y| < prime) : x = y := by
  have := zero_of_small h (by have := abs_sub x y; omega); omega
theorem near_eq {x y : ℤ} (h : prime ∣ x - y) (h1 : -2 ^ 127 ≤ x - y := by omega) (h2 : x - y ≤ 2 ^ 127 := by omega) : x = y := by have := zero_of_le h h1 h2; omega
theorem laid {b n} {x : ℤ} (h : prime ∣ spell b 0 n - x ∧ Bits b n) (hn : n ≤ 122) (hx : |x| ≤ 2 ^ 126) : spell b 0 n = x := by
  have := h.2.spell 0 n; have := two_pow_le hn; rw [abs_le] at hx; exact near_eq h.1
/-- A comparison. -/
theorem top_bit {b n} {x : ℤ} (h : prime ∣ spell b 0 (n + 1) - (x + 2 ^ n) ∧ Bits b (n + 1)) (hn : n ≤ 121) (hx : |x| ≤ 2 ^ 125) : b n = if 0 ≤ x then 1 else 0 := by
  have p := two_pow_le hn; have q := two_pow_pos n
  have := laid h (by omega) (by rw [abs_le] at *; omega)
  rw [spell_succ, zero_add] at this
  have r := h.2.spell 0 n
  rcases h.2 n (by omega) with g | g <;> rw [g] at this ⊢ <;> split_ifs <;> omega
theorem size_eq {n : ℕ} (h : t < n) : n - 1 + 1 = n := by omega
theorem byPosition_flat (ok : S.ok) (p a) : S.byPosition p a = a [S.row p] := by simp [byPosition, ok.2.2.2.2.2.1.2.1]
theorem overRows_flat (ok : S.ok) (a) : S.overRows a = .sum (S.row 42) (a 42) := by simp [overRows, ok.2.2.2.2.2.1.2.1]
theorem told_flat (ok : S.ok) (key ixs a wrap) : S.told j key ixs a wrap = .sum S.card (.sum (S.its j) (S.picked j (own "number" [.on [S.slot, S.card]]) * (wrap a - own key ixs))) := by simp [told, ok.2.2.2.2.2.1.2.1]

section data
variable (D : Based S.data W)
include D
theorem range_at {v : Var} (hv : v ∈ state :: digits S.byCard ++ digits S.cut) {i} (hi : i ≤ v.top) : W (datum "ends/range" v.top) [i] = i :=
  D.data (_, [v.top], fun l => l.headD 0) (by simp only [data, List.mem_append]; exact .inl (.inl (List.mem_map.2 ⟨v, hv, rfl⟩))) [i] (by simpa using hi)
theorem exists_at {v} (h : v < S.lines) : W (datum "ends/exists") [v] = if v < S.vocabulary then 1 else 0 :=
  D.data (_, [S.lines - 1], fun l => if l.headD 0 < S.vocabulary then 1 else 0) (by simp only [data, List.mem_append, List.mem_cons, true_or, or_true]) [v] (by simp; omega)
theorem lost_val {v : Ix} (h : v.val e < S.lines) : (S.lost v).val W e = S.loss W.weights (v.val e) := by
  have := D.data (datum "ends/lacking", [S.lines - 1], fun l => S.lacking (l.headD 0)) (by simp only [data, List.mem_append, List.mem_cons, true_or, or_true]) [v.val e] (by simp; omega)
  unfold lost loss; split_ifs <;> simp_all [World.weights]
omit D in
theorem three_digits {m x y z : ℕ} (hy : y < m) (hz : z < 32) : t = m * 32 * x + (32 * y + z) ↔ x = t / 32 / m ∧ y = t / 32 % m ∧ z = t % 32 := by
  have := Nat.div_add_mod (t / 32) m
  rw [mul_right_comm]
  refine ⟨fun g => ?_, fun ⟨a, b, c⟩ => by rw [a, b, c]; omega⟩
  rw [show t / 32 = m * x + y by omega, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy]; omega
omit D in
theorem across {m x y u v i k lag : ℕ} (hl : lag = 1 ∨ lag = 2) (hu : u < m) (hv : v < m) (hi : i < 32) (hk : k < 32) :
    (if x = y ∧ 32 * v + k + lag = 32 * u + i then 1 else 0) + (if x = y + 1 ∧ u = 0 ∧ v = m - 1 ∧ 32 + i = k + lag then 1 else 0) =
      if 32 * (m * y + v) + k + lag = 32 * (m * x + u) + i then (1 : ℤ) else 0 := by
  rcases Nat.lt_trichotomy x y with g | rfl | g
  · have := Nat.mul_le_mul_left m g; rw [Nat.mul_succ] at this; split_ifs <;> omega
  · split_ifs <;> omega
  · rcases (show x = y + 1 ∨ y + 2 ≤ x by omega) with rfl | g
    · rw [Nat.mul_succ]; split_ifs <;> omega
    · have := Nat.mul_le_mul_left m g; rw [Nat.mul_add] at this; split_ifs <;> omega
omit D in
theorem onCard_val {p n a} (ok : S.ok) (sp : S.spread) (hp : p < n) (h : e (S.row p) < S.rows) : let t := e (S.row p); let m := S.spans / S.owners
    (t / 32 / m < S.owners ∧ 0 < m ∧ S.rows = 32 * (m * S.owners)) ∧ (S.onCard p n a).val W e = (a (S.ownerAt n) (S.heldAt (n + 1)) (placeAt (n + 2))).val W
      (update (update (update e (S.ownerAt n) (t / 32 / m)) (S.heldAt (n + 1)) (t / 32 % m)) (placeAt (n + 2)) (t % 32)) := by
  intro t m
  obtain ⟨⟨-, -, -, p0, -, o0, k⟩, r, -⟩ := ok
  have k : m * S.owners = S.spans := Nat.div_mul_cancel (k sp).2.1
  have m0 : 0 < m := Nat.pos_of_mul_pos_right (k ▸ p0)
  have c : t / 32 / m < S.owners := Nat.div_lt_of_lt_mul (by omega)
  have := Nat.mod_lt (t / 32) m0
  let F (x y z : ℕ) := (a (S.ownerAt n) (S.heldAt (n + 1)) (placeAt (n + 2))).val W (update (update (update e (S.ownerAt n) x) (S.heldAt (n + 1)) y) (placeAt (n + 2)) z)
  refine ⟨⟨c, m0, by omega⟩, ?_⟩
  have one {v : Var} {d} (hd : d ≤ v.top) {f g : ℕ → ℤ} (h : ∀ i ≤ v.top, f i = (if i = d then 1 else 0) * g i) : ∑ i ∈ range (v.top + 1), f i = g d := by
    rw [sum_congr rfl fun i hi => h i (Nat.le_of_lt_succ (mem_range.1 hi))]; simp; omega
  refine one (v := S.ownerAt n) (g := fun x => F x (t / 32 % m) (t % 32)) (by simp only; omega) fun x _ => one (v := S.heldAt (n + 1)) (g := fun y => _ * F x y (t % 32)) (by simp only; omega) fun y hy =>
    one (v := placeAt (n + 2)) (g := fun z => _ * (_ * F x y z)) (by simp only; omega) fun z hz => ?_
  simp only at hy hz
  have q := three_digits (t := t) (x := x) (show y < m by omega) (show z < 32 by omega)
  have v : (radix [S.ownerAt n, S.heldAt (n + 1), placeAt (n + 2)]).val (update (update (update e (S.ownerAt n) x) (S.heldAt (n + 1)) y) (placeAt (n + 2)) z) = m * 32 * x + (32 * y + z) := by
    simp [show S.spans / S.owners - 1 + 1 = m from size_eq m0]
  have u : update (update (update e (S.ownerAt n) x) (S.heldAt (n + 1)) y) (placeAt (n + 2)) z (S.row p) = t := by simp [hp.ne, show p ≠ n + 1 by omega, show p ≠ n + 2 by omega, t]
  rw [List.foldr, Ex.val_mul, Ex.val_tie, v, val_var, u, if_congr q rfl rfl]
  simp only [ite_and, F]; split_ifs <;> simp
theorem behind_val {lag p} (ok : S.ok) (sp : S.spread) (hl : lag = 1 ∨ lag = 2) (hp : p < 70) (h : e (S.row p) < S.rows) (h' : e (S.row 41) < S.rows) :
    (S.behind lag p).val W e = if e (S.row 41) + lag = e (S.row p) then 1 else 0 := by
  obtain ⟨⟨c, m0, r⟩, g⟩ := onCard_val (W := W) (n := 70) ok sp hp h
  rw [behind, g]
  obtain ⟨⟨c', -⟩, g'⟩ := onCard_val (W := W) (n := 73) (p := 41) (e := update (update (update e (S.ownerAt 70) (e (S.row p) / 32 / (S.spans / S.owners))) (S.heldAt 71) (e (S.row p) / 32 % (S.spans / S.owners))) (placeAt 72) (e (S.row p) % 32)) ok sp (by omega) (by simpa using h')
  rw [g']
  simp only [ne_eq, Var.mk.injEq, Nat.reduceEqDiff, and_false, not_false_eq_true, update_of_ne] at c'
  generalize hm : S.spans / S.owners = m at *
  generalize ht : e (S.row p) = t at *
  generalize hs : e (S.row 41) = s at *
  have a := Nat.mod_lt (t / 32) m0; have a' := Nat.mod_lt (s / 32) m0; have b := Nat.div_add_mod (t / 32) m; have b' := Nat.div_add_mod (s / 32) m
  have hd : S.held = m * 32 := by simp [held, sp, hm]
  have m1 := D.data (datum "ends/back" lag, [S.held - 1, S.held - 1], fun l => if l.getD 1 0 = l.headD 0 - lag then 1 else 0)
    (by rcases hl with rfl | rfl <;> simp only [data, List.mem_append, List.flatMap_cons, List.mem_cons, true_or, or_true]) [32 * (t / 32 % m) + t % 32, 32 * (s / 32 % m) + s % 32] (by simp; omega)
  have m2 := D.data (datum "ends/inside" lag, [S.held - 1], fun l => if lag ≤ l.headD 0 then 1 else 0)
    (by rcases hl with rfl | rfl <;> simp only [data, List.mem_append, List.flatMap_cons, List.mem_cons, true_or, or_true]) [32 * (t / 32 % m) + t % 32] (by simp; omega)
  have m3 := D.data (datum "ends/before", [S.owners - 1, S.owners - 1], fun l => if l.headD 0 = l.getD 1 0 + 1 then 1 else 0)
    (by simp only [data, crossing, sp, if_true, List.mem_append, List.mem_cons, true_or, or_true]) [t / 32 / m, s / 32 / m] (by simp; omega)
  have m4 := D.data (datum "ends/across" lag, [31, 31], fun l => if 32 + l.headD 0 = l.getD 1 0 + lag then 1 else 0)
    (by rcases hl with rfl | rfl <;> simp only [data, crossing, sp, if_true, List.mem_append, List.map_cons, List.mem_cons, true_or, or_true]) [t % 32, s % 32] (by simp; omega)
  simp only at m1 m2 m3 m4
  have := across (x := t / 32 / m) (y := s / 32 / m) hl a a' (Nat.mod_lt t (by omega)) (Nat.mod_lt s (by omega))
  rw [b, b', Nat.div_add_mod, Nat.div_add_mod] at this
  rw [← this]
  simp [Ix.val_on, hm, hs, m1, m2, m3, m4]
  generalize t / 32 / m = x; generalize s / 32 / m = y; generalize t / 32 % m = u; generalize s / 32 % m = v; generalize t % 32 = i; generalize s % 32 = k
  congr 1 <;> split_ifs <;> omega
theorem back_val {lag p a} (ok : S.ok) (hl : lag = 1 ∨ lag = 2) (hp : p = 40 ∨ p = 42) (h : e (S.row p) < S.rows) :
    (S.back lag a p).val W e = if lag ≤ e (S.row p) then (a 41).val W (update e (S.row 41) (e (S.row p) - lag)) else 0 := by
  have q : p ≠ 41 := by omega
  by_cases sp : S.spread
  · simp only [back, sp, if_true, Ex.val_sum, size_eq h]
    rw [sum_congr rfl fun i hi => by rw [Ex.val_mul, behind_val D ok sp hl (by omega) (by simpa [q] using h) (by simpa using hi)]]
    simp only [update_self, ne_eq, Var.mk.injEq, q, and_false, not_false_eq_true, update_of_ne]
    split_ifs with k
    · rw [sum_eq_single_of_mem (e (S.row p) - lag) (by simp; omega) fun i _ _ => by rw [if_neg (by omega), zero_mul], if_pos (by omega), one_mul]
    · exact sum_eq_zero fun i _ => by rw [if_neg (by omega), zero_mul]
  have hd : S.held = S.rows := if_neg sp
  have m1 (i) (hi : i ∈ range S.rows) := D.data (datum "ends/back" lag, [S.held - 1, S.held - 1], fun l => if l.getD 1 0 = l.headD 0 - lag then 1 else 0)
    (by rcases hl with rfl | rfl <;> simp only [data, List.mem_append, List.flatMap_cons, List.mem_cons, true_or, or_true]) [e (S.row p), i] (by simp at hi ⊢; omega)
  have m2 := D.data (datum "ends/inside" lag, [S.held - 1], fun l => if lag ≤ l.headD 0 then 1 else 0)
    (by rcases hl with rfl | rfl <;> simp only [data, List.mem_append, List.flatMap_cons, List.mem_cons, true_or, or_true]) [e (S.row p)] (by simp; omega)
  simp only [back, if_neg sp, byPosition_flat ok, Ex.val_sum, size_eq h]
  rw [sum_congr rfl fun i hi => by simp [q]; rw [m1 i hi, m2]]
  simp; omega
end data

/-- The index points at row t of slot s of card c. -/
structure Here (S : Model) (c s t : ℕ) (e : Env) : Prop where
  ok : Ok e
  card : e S.card = c
  slot : e S.slot = s
  row : e S.row = t
theorem Here.set (h : Here S c s t e) {v : Var} {i} (hi : i ≤ v.top) (hv : v.name ≠ 0 ∧ v.name ≠ 1 ∧ v.name ≠ 40 := by simp) : Here S c s t (update e v i) :=
  ⟨h.ok.update hi, by rw [update_of_ne fun g => hv.1 (by rw [← g]), h.card], by rw [update_of_ne fun g => hv.2.1 (by rw [← g]), h.slot],
    by rw [update_of_ne fun g => hv.2.2 (by rw [← g]), h.row]⟩
theorem here (hc : c < S.cards) (hs : s < S.slots) (ht : t < S.rows) : ∃ e, Here S c s t e :=
  ⟨update (update (update (fun _ => 0) S.card c) S.slot s) S.row t, ((ok_zero.update (by simp; omega)).update (by simp; omega)).update (by simp; omega), by simp, by simp, by simp⟩

theorem digit_hot {key v e₀} (H : (S.digitRules key v).Hold W) (h₀ : Here S c s t e₀) (hb : v.top ≤ 2 ^ 20) (hv : v.name ≠ 0 ∧ v.name ≠ 1 ∧ v.name ≠ 40 := by simp) :
    ∃ d ≤ v.top, ∀ e, Here S c s t e → (S.digitOn key v).val W e = if e v = d then 1 else 0 := by
  by_cases z : v.top = 0
  · exact ⟨0, by omega, fun e h => by have := h.ok v; simp [digitOn, z]; omega⟩
  have val (e) (h : Here S c s t e) : (S.digitOn key v).val W e = W (cell key) [0, c, s, t, e v] := by simp [digitOn, z, planes, h.card, h.slot, h.row]
  simp only [digitRules, z, if_false, Rules.Hold, at_iff, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at H
  have b : Bits (fun i => W (cell key) [0, c, s, t, i]) (v.top + 1) := fun i hi => by
    have h := h₀.set (Nat.le_of_lt_succ hi) hv
    simpa [planes, h.card, h.slot, h.row] using (H _ h.ok).2 0 one_pos
  have := (H _ h₀.ok).1
  rw [Ex.val_sub, Ex.val_sum, sum_congr rfl fun i hi => val _ (h₀.set (Nat.le_of_lt_succ (mem_range.1 hi)) hv)] at this
  simp only [update_self, Ex.val_one] at this
  have bs := b.sum
  obtain ⟨d, hd, g⟩ := b.one_hot (near_eq this)
  exact ⟨d, by omega, fun e h => (val e h).trans (g _ (Nat.lt_succ_of_le (h.ok v)))⟩
theorem sum_one {v : Var} {d} (hd : d ≤ v.top) {f g : ℕ → ℤ} (h : ∀ i ≤ v.top, f i = (if i = d then 1 else 0) * g i) : ∑ i ∈ range (v.top + 1), f i = g d := by
  rw [sum_congr rfl fun i hi => h i (Nat.le_of_lt_succ (mem_range.1 hi))]; simp; omega
/-- The expression reads its index, and no digit. -/
def Reads (W : World) (a : Ix → Ex) : Prop := ∀ K e i j k l, let e' := update (update (update (update e (part K) i) (block K) j) (entry K) k) lane l
  (a (.on (digits K))).val W e' = (a (.num ((Ix.on (digits K)).val e'))).val W e
/-- The row has position o in its request. -/
def Placed (S : Model) (W : World) (e : Env) (o : ℕ) : Prop := o ≤ e S.row ∧ ∀ n e' a (G : ℕ → ℕ → ℤ), Ok e' → e' S.card = e S.card ∧ e' S.slot = e S.slot ∧ e' S.row = e S.row →
  (∀ e l, (a l).val W e = G ((radix l).val e) (e (lagOf n))) → (S.byPosition 40 a).val W e' = G o (e' (lagOf n))
theorem placed_flat (ok : S.packed = false) : S.Placed W e (e S.row) := ⟨le_rfl, fun _ _ _ _ _ h k => by simp [byPosition, ok, k, h]⟩
/-- The window of a probe's hits. -/
def Wide (S : Model) (n : ℕ) : Prop := 0 < n ∧ (1 < n → S.spread = false ∧ n ∈ S.windows)
theorem testable.wide (x : S.testable) (h : j < S.many) : S.Wide (S.hitting j).1 :=
  ⟨(x.2 j h).1.1, fun z => ⟨((x.2 j h).2.1 (.inl z)).1 z, List.mem_dedup.2 (List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_range.2 h), decide_eq_true z⟩)⟩⟩
theorem Placed.windowed {o a n} (P : S.Placed W e o) (D : Based S.data W) (x : S.Wide n) (he : Ok e) : (S.windowed n a).val W e =
    if n ≤ 1 then (a 40).val W e else ∑ k ∈ range (min n (o + 1)), (a 41).val W (update (update e (lagOf n) k) (S.row 41) (e S.row - k)) := by
  unfold Model.windowed; split_ifs with z; · rw [Ex.val_mul, P.2 0 e _ 1 he ⟨rfl, rfl, rfl⟩ fun _ _ => rfl]; exact mul_one _
  have m (q) (h : q ∈ S.crossing) := D.data q (List.mem_append_right _ (List.mem_append_right _ h)); have := he S.row; have := P.1
  simp only [crossing, (x.2 (not_le.1 z)).1, Bool.false_eq_true, if_false, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons] at m; replace m := m.2 n (x.2 (not_le.1 z)).2
  rw [Ex.val_sum, size_eq x.1, show range (min _ _) = {k ∈ range n | k ≤ o} by ext; simp, sum_filter]
  refine sum_congr rfl fun k hk => sum_one (v := S.row 41) (d := e S.row - k) (g := fun i => if k ≤ o then (a 41).val W (update (update e (lagOf n) k) (S.row 41) i) else 0) ((Nat.sub_le ..).trans (he S.row)) fun i hi => ?_
  replace hk := Nat.le_sub_one_of_lt (mem_range.1 hk)
  rw [Ex.val_mul, Ex.val_mul, P.2 n _ _ (W (datum "ends/within" n) [·, ·]) ((he.update (v := lagOf n) hk).update hi) (by simp) fun _ _ => by simp [Ix.val_on]]
  have lt : k < n := Nat.lt_of_le_sub_one x.1 hk
  have w := m.1 [n * e S.row + k, i] (.cons (Nat.le_sub_one_of_lt ((Nat.add_lt_add_left lt _).trans_le ((Nat.mul_le_mul_left n (Nat.succ_le_succ (he S.row))).trans_eq (mul_comm ..)))) (.cons hi .nil))
  simp [Ix.val_on, size_eq x.1, w, Nat.mul_add_div x.1, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, m.2.1 [o, k] (.cons (P.1.trans (he S.row)) (.cons hk .nil))]
/-- The index differs on summed axes only. -/
def Close (p : ℕ) (e e' : Env) : Prop := (Ok e' ∧ 40 ≤ p) ∧ ∀ v : Var, v.name ∉ [41, 42, 192] → e' v = e v
theorem Placed.sum {o n} (P : S.Placed W e o) (D : Based S.data W) (x : S.Wide n) (he : Ok e) (a) (F : ℕ → ℤ) (h : ∀ p e', Close p e e' → (a p).val W e' = F (e' (S.row p))) :
    (S.windowed n a).val W e = ∑ k ∈ range (min n (o + 1)), F (e S.row - k) := by
  have := x.1; rw [P.windowed D x he]; split; · rw [show min _ _ = 1 by omega, sum_range_one]; exact h _ _ ⟨⟨he, le_rfl⟩, fun _ _ => rfl⟩
  exact sum_congr rfl fun k m => (h _ _ ⟨⟨(he.update (v := lagOf n) (i := k) (by simp at m ⊢; omega)).update (v := S.row 41) ((Nat.sub_le ..).trans (he S.row)), by omega⟩, fun v n => by rw [update_of_ne, update_of_ne] <;> (rintro rfl; simp at n)⟩).trans (by simp)
theorem which_lt (he : Ok e) : e S.which < S.many := Nat.lt_succ_of_le (he S.which)
theorem among_val {P l} (he : Ok e) : (S.among P l).val W e = if P (e S.which) then 1 else 0 := by
  unfold among; split; · rename_i h; rw [if_pos (h.1 _ (which_lt he))]; rfl
  rw [Ex.val_total, List.map_map, ← List.sum_toFinset _ (List.nodup_range.filter _)]; simp [which_lt he]
theorem byKind_val {α} [DecidableEq α] {kind : ℕ → α} {f l} (he : Ok e) : (S.byKind kind f l).val W e = (f (kind (e S.which))).val W e := by
  rw [byKind, Ex.val_total, List.map_map, ← List.sum_toFinset _ (List.nodup_dedup _)]; simp only [comp, Ex.val_mul, among_val he, decide_eq_true_eq, ite_mul, one_mul, zero_mul, sum_ite_eq]
  exact if_pos (List.mem_toFinset.2 (List.mem_dedup.2 (List.mem_map_of_mem (List.mem_range.2 (which_lt he)))))
theorem led_val {c N} {sum : (ℕ → Ex) → Ex} {a : ℕ → Ex} {T : Ex} {sum' : (ℕ → ℤ) → ℤ} {F : ℕ → ℤ} (he : Ok e) (ad : ∀ (a : ℕ → Ex) (F : ℕ → ℤ), (∀ p e', Close p e e' → Ex.val W (a p) e' = F (e' (S.row p))) → Ex.val W (sum a) e = sum' F)
    (h : ∀ p e', Close p e e' → (a p).val W e' = F (e' (S.row p)) ∧ T.val W e' = N) : (led c sum a T).val W e = led c sum' F N := by
  unfold led; split; · rw [Ex.val_sub, ad _ _ (h · · · |>.1), (h _ _ ⟨⟨he, le_rfl⟩, fun _ _ => rfl⟩).2]
  exact ad _ _ fun p e' k => by split <;> simp only [Ex.val_sub, h p e' k]
theorem led_le {c n} {f u : ℕ → ℤ} {g : ℕ → ℕ} {T A B : ℤ} (h : ∀ k < n, |u k| ≤ 1 ∧ |f (g k)| ≤ A) (k : |T| ≤ B) : |led c (∑ k ∈ range n, u k * · (g k)) f T| ≤ n * A + (if c = 0 then 1 else n) * B := by
  unfold led; split; · exact (abs_sub ..).trans (add_le_add (abs_sum_le fun k m => one_mul A ▸ abs_mul_le (h k m).1 (h k m).2) (by simpa))
  exact (abs_sum_le (A := 1 * (A + B)) fun j m => abs_mul_le (h j m).1 (by have := (h j m).2; dsimp only; rw [abs_le] at *; split <;> omega)).trans_eq (by ring)
/-- One of the two cuts of the lines. -/
def Cuts (S : Model) (K : ℕ × ℕ × ℕ) : Prop := (K = S.byCard ∨ K = S.cut) ∧ 0 < K.1 ∧ 0 < K.2.1 ∧ 0 < K.2.2 ∧ K.1 * K.2.1 * K.2.2 * 32 = S.lines ∧ S.lines ≤ 2 ^ 20
theorem ok.cuts (ok : S.ok) : S.Cuts S.byCard ∧ S.Cuts S.cut := by
  have ⟨⟨_, _, _, _, _, c0, _⟩, _, ⟨b0, e0, _, l1, _⟩, _, ⟨_, _, _, _, _, _, _, _, _, _, _, k⟩, _⟩ := ok
  have : 0 < S.cut.1 * S.cut.2.1 * S.cut.2.2 * 32 := by rw [k, lines]; positivity
  simp only [and_true, Nat.ofNat_pos, CanonicallyOrderedAdd.mul_pos] at this
  exact ⟨⟨.inl rfl, c0, b0, e0, rfl, l1⟩, .inr rfl, this.1.1, this.1.2, this.2, k, l1⟩
theorem digits_val {d0 d1 d2 d3} (ok : S.Cuts K) (e : Env) : (Ix.on (digits K)).val (update (update (update (update e (part K) d0) (block K) d1) (entry K) d2) lane d3) = K.2.1 * K.2.2 * 32 * d0 + K.2.2 * 32 * d1 + 32 * d2 + d3 := by
  simp [Ix.val_on, size_eq ok.2.2.1, size_eq ok.2.2.2.1]; ring
abbrev Lit (S : Model) (W : World) (c s t : ℕ) (key : String) (v : Var) (d : ℕ) : Prop := d ≤ v.top ∧ ∀ e, Here S c s t e → (S.digitOn key v).val W e = if e v = d then 1 else 0
/-- Picking reads the same in any world with these tables. -/
theorem under_val (ok : S.ok) (h : e S.word < S.lines) : S.under.val W e = if e S.word < S.clear then 1 else 0 := by
  obtain ⟨-, c0, b0, e0, k, -⟩ := id ok.cuts.2
  have lt {n a b : ℕ} (p : 0 < n) : (a < b ↔ a / n < b / n ∨ a / n = b / n ∧ a % n < b % n) := by
    have := Nat.div_add_mod a n; have := Nat.div_add_mod b n; have := Nat.mod_lt a p; have := Nat.mod_lt b p
    rcases lt_trichotomy (a / n) (b / n) with g | g | g; exacts [by have := Nat.mul_le_mul_left n g; simp only [Nat.mul_succ] at this; omega, by simp only [g, lt_irrefl, false_or, true_and] at *; omega, by have := Nat.mul_le_mul_left n g; simp only [Nat.mul_succ] at this; omega]
  have eq {n a b x : ℕ} (p : b < n) : n * a + b = x ↔ a = x / n ∧ b = x % n := ⟨by rintro rfl; simp [Nat.mul_add_div (p.trans_le' b.zero_le), Nat.div_eq_of_lt p, Nat.mod_eq_of_lt p], by rintro ⟨rfl, rfl⟩; exact Nat.div_add_mod ..⟩
  obtain ⟨p, z⟩ : S.inPiece ∣ S.cut.2.2 := by
    unfold inPiece; split; swap; rfl
    rw [cut, ‹S.ownCut = _›]; exact Nat.findGreatest_spec (P := (· ∣ S.entries)) (m := 1) (by split <;> omega) (one_dvd _)
  obtain ⟨n0, p0⟩ := Nat.pos_of_mul_pos_right (z ▸ e0) |> And.intro <| Nat.pos_of_mul_pos_left (z ▸ e0)
  rw [under, pile, inner]; generalize S.inPiece = n at *; rw [show S.cut.2.2 / n = p by rw [z, Nat.mul_div_cancel_left _ n0]]
  have := Nat.mod_lt (e S.word / 32 / n / p) b0; have := Nat.mod_lt (e S.word / 32 / n) p0; have := Nat.mod_lt (e S.word / 32) n0
  have : e S.word / 32 / n / p / S.cut.2.1 < S.cut.1 := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (h.trans_eq (by rw [← k, z]; ring)))))
  refine sum_one (v := part _) (d := e S.word / 32 / n / p / S.cut.2.1) (g := fun _ => _) (by simp only; omega) fun a _ => sum_one (v := block _) (d := e S.word / 32 / n / p % S.cut.2.1) (g := fun _ => _) (by simp only; omega) fun b hb =>
    sum_one (v := ⟨_, 190⟩) (d := e S.word / 32 / n % p) (g := fun _ => _) (by simp only; omega) fun d hd => sum_one (v := ⟨_, 191⟩) (d := e S.word / 32 % n) (g := fun _ => _) (by simp only; omega) fun c hc =>
    sum_one (v := lane) (d := e S.word % 32) (g := fun _ => _) (by simp only; omega) fun l hl => ?_
  simp only at hb hc hd hl
  rw [List.foldr, Ex.val_mul, Ex.val_tie, show Aff.val _ (radix _) = 32 * (n * (p * (S.cut.2.1 * a + b) + d) + c) + l by simp [size_eq b0, size_eq n0, size_eq p0]; ring]
  have al (v : Var) (e : Env) (h : e v ≤ v.top) : (allOf v).val W e = 1 := by unfold allOf; split <;> simp [comp_def, sum_map_range, Nat.lt_succ_iff, h]
  have ls (v n a e) {P r} [Decidable P] (h : Ex.val W a e = if P then 1 else 0) (k : Ex.val W r e = 1) : (less v n a r).val W e = if e v < n ∨ e v = n ∧ P then 1 else 0 := by simp [less, comp_def, sum_map_range, h, k]; split_ifs <;> first | rfl | omega | (simp_all; done) | (simp_all; omega)
  rw [ls _ _ _ _ (ls _ _ _ _ (ls _ _ _ _ (ls _ _ _ _ (ls _ _ _ _ (if_neg id).symm rfl) rfl) (al _ _ (by simpa using hc))) (by rw [Ex.val_mul, al _ _ (by simpa using hd), al _ _ (by simpa using hc), one_mul]))
    (by rw [Ex.val_mul, Ex.val_mul, al _ _ (by simpa using hb), al _ _ (by simpa using hd), al _ _ (by simpa using hc), one_mul, one_mul])]
  simp only [lt (b := S.clear) (show 0 < 32 by omega), lt (b := S.clear / 32) n0, lt (b := S.clear / 32 / n) p0, lt (b := S.clear / 32 / n / p) b0, eq (show l < 32 by omega), eq (show c < n by omega), eq (show d < p by omega), eq (show b < S.cut.2.1 by omega), ite_zero_mul_ite_zero]
  have q (x y n : ℕ) : x = y ↔ x / n = y / n ∧ x % n = y % n := ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by rw [← Nat.div_add_mod x n, h.1, h.2, Nat.div_add_mod]⟩
  refine if_congr ?_ (by simp) rfl; rw [q (e S.word / 32) (S.clear / 32) n, q (e S.word / 32 / n) (S.clear / 32 / n) p, q (e S.word / 32 / n / p) (S.clear / 32 / n / p) S.cut.2.1]; simp; clear * -; omega
theorem hot_in {k0 k1 k2 k3 d0 d1 d2 d3 x} (ok : S.Cuts K) (D : Based S.data W) (l0 : Lit S W c s t k0 (part K) d0) (l1 : Lit S W c s t k1 (block K) d1) (l2 : Lit S W c s t k2 (entry K) d2)
    (l3 : Lit S W c s t k3 lane d3) (hx : x = K.2.1 * K.2.2 * 32 * d0 + K.2.2 * 32 * d1 + 32 * d2 + d3) (e) (h : Here S c s t e) :
    (S.spelled K k0 k1 k2 k3).val W e = x ∧ ∀ V : World, (∀ key, V (cell key) = W (cell key)) → ∀ a, Reads V a → (S.picking K k0 k1 k2 k3 a).val V e = (a (.num x)).val V e := by
  obtain ⟨⟨p0, h0⟩, ⟨p1, h1⟩, ⟨p2, h2⟩, p3, h3⟩ := And.intro l0 (And.intro l1 (And.intro l2 l3))
  subst hx
  refine ⟨?_, fun V same a ha => ?_⟩
  · have cnt {key v d} (hv : v ∈ (digits K)) (p : d ≤ v.top) (g : ∀ e, Here S c s t e → (S.digitOn key v).val W e = if e v = d then 1 else 0) : (counting v (S.digitOn key v)).val W e = d :=
      sum_one (g := fun i => (i : ℤ)) p fun i hi => by
        rw [Ex.val_mul, g _ (h.set hi (by simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> simp)), mul_comm]; simp [range_at D (.tail _ (List.mem_append.2 (ok.1.imp (· ▸ hv) (· ▸ hv)))) hi]
    simp only [spelled, Ex.val_add, Ex.val_mul, cnt (by simp) p0 h0, cnt (by simp) p1 h1, cnt (by simp) p2 h2, cnt (by simp) p3 h3]; simp
  · rw [← digits_val ok e, ← ha]
    let F (i j k l : ℕ) := (a (.on (digits K))).val V (update (update (update (update e (part K) i) (block K) j) (entry K) k) lane l)
    have alike (key v e) : (S.digitOn key v).val V e = (S.digitOn key v).val W e := by unfold digitOn; split <;> simp [planes, same]
    refine sum_one (g := fun i => F i d1 d2 d3) p0 fun i hi => sum_one (g := fun j => _ * F i j d2 d3) p1 fun j hj =>
      sum_one (g := fun k => _ * (_ * F i j k d3)) p2 fun k hk => sum_one (g := fun l => _ * (_ * (_ * F i j k l))) p3 fun l hl => ?_
    have g := (((h.set hi).set hj).set hk).set hl
    simp only [List.foldr, Ex.val_mul, alike, h0 _ g, h1 _ g, h2 _ g, h3 _ g, F]
    simp only [update_self, ne_eq, Var.mk.injEq, Nat.reduceEqDiff, and_false, not_false_eq_true, update_of_ne]; ring
theorem hot_of {k0 k1 k2 k3 d0 d1 d2 d3 x} (ok : S.Cuts K) (D : Based S.data W) (l0 : Lit S W c s t k0 (part K) d0) (l1 : Lit S W c s t k1 (block K) d1) (l2 : Lit S W c s t k2 (entry K) d2)
    (l3 : Lit S W c s t k3 lane d3) (hx : x = K.2.1 * K.2.2 * 32 * d0 + K.2.2 * 32 * d1 + 32 * d2 + d3) (e) (h : Here S c s t e) :
    (S.spelled K k0 k1 k2 k3).val W e = x ∧ ∀ a, Reads W a → (S.picking K k0 k1 k2 k3 a).val W e = (a (.num x)).val W e := (hot_in ok D l0 l1 l2 l3 hx e h).imp_right (· W fun _ => rfl)
theorem hot {k0 k1 k2 k3 e₀} (ok : S.Cuts K) (D : Based S.data W) (H : (S.hotRules K k0 k1 k2 k3).Hold W) (h₀ : Here S c s t e₀) : ∃ x < S.lines, ∀ e, Here S c s t e →
    (S.spelled K k0 k1 k2 k3).val W e = x ∧ ∀ V : World, (∀ key, V (cell key) = W (cell key)) → ∀ a, Reads V a → (S.picking K k0 k1 k2 k3 a).val V e = (a (.num x)).val V e := by
  have ⟨_, c0, b0, e0, l0, l1⟩ := ok
  have := (Nat.le_mul_of_pos_right K.1 b0).trans (Nat.le_mul_of_pos_right _ e0)
  have l2 : K.2.1 * K.2.2 ≤ K.1 * K.2.1 * K.2.2 := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ c0
  have := Nat.le_mul_of_pos_left K.2.2 b0; have := Nat.le_mul_of_pos_right K.2.1 e0
  obtain ⟨d0, h0⟩ := digit_hot (H.of_all (R := S.digitRules k0 (part K)) (by simp)) h₀ (by simp; omega)
  obtain ⟨d1, h1⟩ := digit_hot (H.of_all (R := S.digitRules k1 (block K)) (by simp)) h₀ (by simp; omega)
  obtain ⟨d2, h2⟩ := digit_hot (H.of_all (R := S.digitRules k2 (entry K)) (by simp)) h₀ (by simp; omega)
  obtain ⟨d3, h3⟩ := digit_hot (H.of_all (R := S.digitRules k3 lane) (by simp)) h₀ (by simp)
  refine ⟨_, ?_, hot_in ok D h0 h1 h2 h3 rfl⟩
  have := radix_lt ((((h₀.ok.update h0.1).update h1.1).update h2.1).update h3.1) (digits K)
  rw [← Ix.val_on, digits_val ok] at this; simpa [← l0, size_eq b0, size_eq e0, size_eq c0, mul_assoc] using this

theorem cutAt_le {n} (h : j ≤ S.cuts n) : S.cutAt n j ≤ n := Nat.sub_le_of_le_add (Nat.div_le_of_le_mul (by rw [mul_comm (S.cuts n)]; exact Nat.mul_le_mul_left _ h))
theorem cutAt_lt {n} (s0 : 0 < n) (a0 : 0 < S.atOnce) (hj : j < S.cuts n) : S.cutAt n j < S.cutAt n (j + 1) := by
  have f : 4 * S.fewer ≤ S.atOnce := by unfold fewer; split <;> omega
  have m : S.cuts n * S.atOnce ≤ n + S.fewer + S.atOnce - 1 := Nat.div_mul_le_self ..
  have le : (S.fewer + 1) * S.cuts n ≤ n + S.fewer := by
    obtain ⟨i, k⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hj)
    have := Nat.mul_le_mul_left i f; have := Nat.mul_le_mul_left i a0
    rw [k] at m ⊢; rcases i.eq_zero_or_pos with rfl | n0; · omega
    rcases S.fewer.eq_zero_or_pos with z | z; · rw [z, Nat.succ_mul] at m; rw [z]; omega
    have := Nat.mul_le_mul_right S.fewer n0; have := Nat.mul_le_mul_left i z; simp only [Nat.add_mul, Nat.mul_add, mul_comm S.fewer i, mul_left_comm i 4] at *; omega
  have : (n + S.fewer) * j / S.cuts n + (S.fewer + 1) ≤ (n + S.fewer) * (j + 1) / S.cuts n := by
    rw [← Nat.add_mul_div_right _ _ (by omega)]; exact Nat.div_le_div_right (by rw [Nat.mul_succ]; omega)
  unfold cutAt; generalize _ * j / _ = x at *; omega
theorem cutAt_ends {n} (s0 : 0 < n) (a0 : 0 < S.atOnce) : 0 < S.cuts n ∧ S.cutAt n 0 = 0 ∧ S.cutAt n (S.cuts n) = n :=
  have p : 0 < S.cuts n := Nat.div_pos (by omega) a0; ⟨p, by simp [cutAt], by rw [cutAt, Nat.mul_div_cancel _ p, Nat.add_sub_cancel]⟩
theorem first_zero : S.first 0 = 0 := by
  have : ∀ n, S.cutAt n 0 = 0 := by simp [cutAt]
  simp only [first, this, Nat.zero_sub]; split_ifs with g h <;> first | rfl | skip
  exact (Nat.eq_zero_or_pos (S.slots / 2)).resolve_right fun z => h (cutAt_ends z g.2.1).1
theorem first_le (h : j ≤ S.turns) : S.first j ≤ S.slots := by
  unfold turns at h; unfold first; dsimp only; split_ifs at h ⊢ with a b
  exacts [(cutAt_le b.le).trans (Nat.div_le_self ..), by have := cutAt_le (S := S) (n := S.slots / 2) (j := j - S.cuts (S.slots / 2)) (by omega); omega, cutAt_le h]
theorem first_lt (s0 : 0 < S.slots) (a0 : 0 < S.atOnce) (hj : j < S.turns) : S.first j < S.first (j + 1) := by
  unfold turns at hj; unfold first; dsimp only; split_ifs at hj ⊢ with a b c c; rotate_right; · exact cutAt_lt s0 a0 hj
  all_goals have z : 0 < S.slots / 2 ∧ 0 < S.atOnce := by omega
  · exact cutAt_lt z.1 z.2 b
  · have := cutAt_lt z.1 z.2 b; rw [show j + 1 = S.cuts (S.slots / 2) by omega, (cutAt_ends z.1 z.2).2.2] at this; omega
  · omega
  · rw [Nat.succ_sub (by omega)]; exact Nat.add_lt_add_left (cutAt_lt z.1 z.2 (by omega)) _
theorem turn_of (ok : 0 < S.atOnce) (hs : s < S.slots) : ∃ j < S.turns, S.first j ≤ s ∧ s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots := by
  have (n) (h : n ≤ S.turns) (g : s < S.first n) : ∃ j < S.turns, S.first j ≤ s ∧ s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots := by
    induction n with
    | zero => simp [first_zero] at g
    | succ n ih => by_cases q : s < S.first n; exacts [ih (by omega) q, ⟨n, h, by omega, g, first_le h⟩]
  refine this _ le_rfl ?_
  unfold first turns; dsimp only; split_ifs with a b; rotate_right; · rwa [(cutAt_ends (by omega) ok).2.2]
  · omega
  · rw [two_mul, Nat.add_sub_cancel, (cutAt_ends (by omega) (by omega)).2.2]; omega
theorem turn_lt (s0 : 0 < S.slots) (a0 : 0 < S.atOnce) (hj : j < S.turns) (he : Ok e) : S.first j + e (S.its j) < S.first (j + 1) ∧ S.first j + e (S.its j) < S.slots := by
  have := first_le (S := S) hj; have := first_lt s0 a0 hj; have := he (S.its j); simp only [Nat.succ_eq_add_one] at *; omega
theorem picked_any {a} (h : S.first j + e (S.its j) < S.slots) : (S.picked j a).val W e = a.val W (update e S.slot (S.first j + e (S.its j))) :=
  sum_one (v := S.slot) (g := fun i => a.val W (update e S.slot i)) (by simp; omega) fun i _ => by simp [eq_comm]
theorem picked_val {a} (h : Here S c s t e) (hs : s < S.slots) (g : S.first j + e (S.its j) = s) : (S.picked j a).val W e = a.val W e := by
  rw [picked_any (by omega), g, ← h.slot, update_eq_self]
theorem slot_iff {i k} (hc : c < S.cards) (hi : i < S.cards) : S.cards * k + i = S.cards * s + c ↔ k = s ∧ i = c := digit_eq hi hc
theorem told_val {key ixs a wrap} (ok : S.ok) (h : Here S c s t e) (hc : c < S.cards) (g : S.first j + e (S.its j) = s) (hj : s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots)
    (N : ∀ i, W ⟨.own, 0, "number"⟩ [i] = if i = S.cards * s + c then 1 else 0) : (S.told j key ixs a wrap).val W e = (wrap a).val W e - W ⟨.own, 0, key⟩ (vals e ixs) := by
  rw [told_flat ok]
  let F (i k : ℕ) := (wrap a - own key ixs).val W (update (update e S.card i) (S.its j) k)
  refine (sum_one (v := S.card) (g := fun i => F i (e (S.its j))) (h.ok _) fun i hi => sum_one (g := fun k => _ * F i k) (h.ok _) fun k hk => ?_).trans ?_
  · simp only at hi hk
    rw [Ex.val_mul, picked_any (by simp; omega), ← mul_assoc]; congr 1
    simp [Ix.val_on, N, size_eq hc, slot_iff hc (show i < S.cards by omega), h.card, ← g, ite_and]; split_ifs <;> rfl
  · simp [F]
end KL.Ends.Model
