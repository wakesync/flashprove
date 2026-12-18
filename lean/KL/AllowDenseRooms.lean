-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowDenseRooms.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.MenuParts
import KL.MenuIntsPass
/-! A copy of Allow.WideRooms with one more factor, the mark of a live expert. Advice for rooms under masks, for any family: rooms whose slack fits their limbs have advice. -/
namespace Allow.DenseRooms
open KL KL.Spec Finset Function
open KL.Nemotron (each vals_each)
variable {W : World} {e : Env} {K : Masks} {q : Room} {i : ℕ} {D : Data}
/-- Tensors with shape, least and greatest entry; and expressions with their bounds. -/
abbrev Table := List (Nm × List ℕ × ℤ × ℤ) × List (Ex × ℤ × ℤ)
def Table.Holds (T : Table) (W : World) : Prop := (∀ r ∈ T.1, ∀ l, List.Forall₂ (· ≤ ·) l r.2.1 → r.2.2.1 ≤ W r.1 l ∧ W r.1 l ≤ r.2.2.2) ∧ ∀ r ∈ T.2, ∀ e, r.2.1 ≤ r.1.val W e ∧ r.1.val W e ≤ r.2.2
def interval (T : Table) : Ex → ℤ × ℤ
  | .num c => (c, c)
  | .leaf n ixs => (T.1.find? fun r => r.1 = n ∧ List.Forall₂ (· ≤ ·) (ixs.map Ix.top) r.2.1).elim (-prime, prime) (·.2.2)
  | .tie .. => (0, 1)
  | .add a b => let x := interval T a; let y := interval T b; (x.1 + y.1, x.2 + y.2)
  | .mul a b => let x := interval T a; let y := interval T b
    (if a = b then 0 else min (min (x.1 * y.1) (x.1 * y.2)) (min (x.2 * y.1) (x.2 * y.2)), max (max (x.1 * y.1) (x.1 * y.2)) (max (x.2 * y.1) (x.2 * y.2)))
  | .sum v a => let x := interval T a; (T.2.find? (·.1 = .sum v a)).elim ((v.top + 1 : ℕ) * x.1, (v.top + 1 : ℕ) * x.2) (·.2)
/-- A product of two intervals lies between the products of their ends (R. E. Moore, Interval Analysis, 1966). -/
theorem corners {I J : ℤ × ℤ} {s t : ℤ} (hs : s ∈ Set.Icc I.1 I.2) (ht : t ∈ Set.Icc J.1 J.2) :
    s * t ∈ Set.Icc (I.1 * J.1 ⊓ I.1 * J.2 ⊓ (I.2 * J.1 ⊓ I.2 * J.2)) (I.1 * J.1 ⊔ I.1 * J.2 ⊔ (I.2 * J.1 ⊔ I.2 * J.2)) := by
  have scale {K : ℤ × ℤ} {r} (hr : r ∈ Set.Icc K.1 K.2) (u : ℤ) : u * r ∈ Set.Icc (u * K.1 ⊓ u * K.2) (u * K.1 ⊔ u * K.2) := by
    obtain ⟨lo, hi⟩ := hr
    rcases le_total 0 u with sign | sign
    · exact ⟨inf_le_of_left_le (by nlinarith), le_sup_of_le_right (by nlinarith)⟩
    · exact ⟨inf_le_of_right_le (by nlinarith), le_sup_of_le_left (by nlinarith)⟩
  have outer := scale hs t
  simp only [mul_comm t] at outer
  exact ⟨(inf_le_inf (scale ht _).1 (scale ht _).1).trans outer.1, outer.2.trans (sup_le_sup (scale ht _).2 (scale ht _).2)⟩
theorem interval_ok {T : Table} (b : Based D W) (h : T.Holds W) : ∀ (a : Ex) {e}, Ok e → (interval T a).1 ≤ a.val W e ∧ a.val W e ≤ (interval T a).2
  | .num _, _, _ => ⟨le_rfl, le_rfl⟩
  | .leaf n ixs, e, he => by
    rw [interval]; cases f : T.1.find? _ with
    | none => have := b.small n (vals e ixs); have := abs_nonneg (W n (vals e ixs)); exact abs_le.1 (show |W n (vals e ixs)| ≤ prime by omega)
    | some r => obtain ⟨rfl, t⟩ := of_decide_eq_true (List.find?_some f :); exact h.1 r (List.mem_of_find?_eq_some f) _ (vals_le he t)
  | .tie .., _, _ => by simp only [interval, Ex.val]; split <;> simp
  | .add x y, _, he => by have := interval_ok b h x he; have := interval_ok b h y he; simp only [interval, Ex.val]; omega
  | .mul x y, _, he => by
    have c := corners (I := interval T x) (J := interval T y) (interval_ok b h x he) (interval_ok b h y he)
    refine ⟨?_, c.2⟩; simp only [interval, Ex.val]; split_ifs with s
    exacts [s ▸ mul_self_nonneg _, c.1]
  | .sum v a, e, he => by
    rw [interval]; cases f : T.2.find? _ with
    | none =>
      have k j (m : j ∈ range (v.top + 1)) := interval_ok b h a (he.update (Nat.le_of_lt_succ (mem_range.1 m)))
      exact ⟨le_trans (by simp) (sum_le_sum fun j m => (k j m).1), (sum_le_sum fun j m => (k j m).2).trans (by simp)⟩
    | some r => exact (of_decide_eq_true (List.find?_some f :) : r.1 = _) ▸ h.2 r (List.mem_of_find?_eq_some f) e
/-- Wherever it is live, the room's slack fits its limbs. -/
def Good (K : Masks) (q : Room) (W : World) : Prop := ∀ e, Ok e →
  (∀ vs x, q.a.free ⊆ vs → (K.live vs x).val W e = 0) ∨ 0 ≤ (K.sums q.a).val W e ∧ (K.sums q.a).val W e < 128 ^ q.limbs
theorem fold_zero {x : Ex} (h : x.val W e = 0) : ∀ vs : List Var, (vs.foldr K.masked x).val W e = 0
  | [] => h
  | v :: vs => by rw [List.foldr_cons, Masks.masked]; cases K.find v <;> simp [fold_zero h vs]
theorem Good.off (h : ∀ e, K.switch.val W e = 0) : Good K q W := fun e _ => .inl fun _ _ _ => by simp [Masks.live, h]
theorem Good.zero {g : Ex} (h : ∀ e, (K.sums g).val W e = 0) : Good K { q with a := g * q.a } W := fun e _ => .inr <| by
  rw [show (K.sums (g * q.a)).val W e = (K.sums g).val W e * (K.sums q.a).val W e from rfl, h, zero_mul]; exact ⟨le_rfl, by positivity⟩
theorem Good.live {n} (L : K.Lives n W) (f : K.fine q.a) (low : ∀ e, Ok e → 0 ≤ (q.a.to (K.sized n)).val W e)
    (high : (∀ e, Ok e → (K.sums q.a).val W e < 128 ^ q.limbs) ∨ ∀ e, Ok e → (q.a.to (K.sized n)).val W e < 128 ^ q.limbs) : Good K q W := fun e he => by
  by_cases c : ∀ v ∈ q.a.free, e v ≤ (K.sized n v).top
  · obtain ⟨e', ok, is⟩ := Masks.cut (K := K) (n := n) e
    have s : (K.sums q.a).val W e = (q.a.to (K.sized n)).val W e' := by
      rw [← Masks.val_sums L q.a f ok]
      exact Ex.val_free _ fun v m => have m := Masks.free_sums _ m; (is v (Masks.free_known _ f v m) (c v m)).symm
    exact .inr ⟨s ▸ low e' ok, high.elim (· e he) fun h => s ▸ h e' ok⟩
  · obtain ⟨v, m, d⟩ := not_forall₂.1 c
    refine .inl fun vs x s => ?_
    suffices k : ∀ l : List Var, v ∈ l → (l.foldr K.masked x).val W e = 0 by simp [Masks.live, k _ (List.mem_dedup.2 (s m))]
    intro l; induction l with
    | nil => nofun
    | cons u l ih =>
      intro k; rcases List.mem_cons.1 k with rfl | k
      · rw [List.foldr_cons, Masks.val_on L he (Masks.free_known _ f _ m), if_neg d]
      · exact fold_zero (ih k) [u]
/-- A room's rules under masks, also with the factor 1 that capped puts in front. -/
def rulesOf (i : ℕ) (x : Masks × Room) : Rules := let R := x.2.rules i; x.1.rules { R with zero := R.zero ++ R.zero.map ((1 : Ex) * ·) ++ R.zero.map (Sized.live * ·) }
def spelled (i : ℕ) (q : Room) : Ex := .upTo q.limbs fun k => .num (128 ^ k) * .leaf ⟨.cell, i, q.key⟩ (.num k :: each q.axes)
def ok (keys : List String) (i : ℕ) (xs : List (Masks × Room)) : Bool := (xs.map (·.2.key)).Nodup && xs.all fun x => x.2.key ∈ keys && x.2.a.free.all (· ∈ x.2.axes) &&
  (x.1.sums x.2.a).names.all (fun n => !(n.kind = .cell ∧ n.key ∈ keys)) && (x.1.head x.2.a).isNone && x.1.sums (spelled i x.2) = spelled i x.2
theorem digits_sum (x : ℤ) : ∀ n, ∑ k ∈ range n, 128 ^ k * (x / 128 ^ k % 128) = x % 128 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, digits_sum x n, pow_succ, Int.emod_def, Int.emod_def, Int.emod_def, Int.ediv_ediv_of_nonneg (by positivity)]; ring
theorem envAt_map {vs : List Var} {v} (m : v ∈ vs) : envAt vs (vs.map e) v = e v := by
  have := List.idxOf_lt_length_of_mem m
  simp [envAt, List.getD_eq_getElem?_getD, this]
theorem fill {keys} {xs : ℕ → List (Masks × Room)} {n} (b : Based D W) (hD : ∀ q ∈ D, q.1.kind ≠ .cell) (o : ∀ i < n, ok keys i (xs i))
    (good : ∀ U, Based D U → (∀ x, ¬(x.kind = .cell ∧ x.key ∈ keys) → U x = W x) → ∀ i < n, ∀ x ∈ xs i, Good x.1 x.2 U) :
    ∃ U, Based D U ∧ (∀ x, ¬(x.kind = .cell ∧ x.key ∈ keys) → U x = W x) ∧ ∀ i < n, ∀ x ∈ xs i, (rulesOf i x).Hold U := by
  let U : World := fun m l => if m.kind = .cell ∧ m.key ∈ keys then
    ((xs m.layer).find? (·.2.key = m.key)).elim 0 (fun x => (x.1.sums x.2.a).val W (envAt x.2.axes l.tail)) / 128 ^ l.headD 0 % 128 else W m l
  have same x (h : ¬(x.kind = .cell ∧ x.key ∈ keys)) : U x = W x := funext fun _ => if_neg h
  have based : Based D U := ⟨fun m l => by
    simp only [U]; split
    · generalize _ / 128 ^ l.headD 0 = y; rw [abs_of_nonneg (by omega), prime_val]; omega
    · exact b.small m l, fun q m l hl => by rw [same _ fun h => hD q m h.1]; exact b.data q m l hl⟩
  refine ⟨U, based, same, fun i hi x m e he => ?_⟩
  have o := o i hi
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Option.isNone_iff_eq_none] at o
  obtain ⟨⟨⟨⟨k, free⟩, names⟩, head⟩, sp⟩ := o.2 x m
  have found : (xs i).find? (·.2.key = x.2.key) = some x := by
    cases f : (xs i).find? (·.2.key = x.2.key) with
    | none => simpa using List.find?_eq_none.1 f x m
    | some y => rw [List.inj_on_of_nodup_map o.1 (List.mem_of_find?_eq_some f) m (of_decide_eq_true (List.find?_some f :))]
  have eq : ∀ (a : Ex) e, (∀ n ∈ a.names, U n = W n) → a.val U e = a.val W e := by
    intro a; induction a with
    | num | tie => intros; rfl
    | leaf n ixs => intro e h; exact congrFun (h n (.head _)) _
    | add a b p q | mul a b p q => intro e h; have h := List.forall_mem_append.1 h; simp only [Ex.val, p e h.1, q e h.2]
    | sum v a p => exact fun e h => sum_congr rfl fun _ _ => p _ h
  have cell j : U ⟨.cell, i, x.2.key⟩ (j :: x.2.axes.map e) = (x.1.sums x.2.a).val U e / 128 ^ j % 128 := by
    rw [eq _ _ fun n m => same n (names n m), ← Ex.val_free (e := envAt x.2.axes (x.2.axes.map e)) _ fun v m => envAt_map (free v (Masks.free_sums _ m))]
    simp only [U, k, and_self, if_true, found, Option.elim_some, List.tail_cons, List.headD_cons]
  have key (vs : List Var) (y : Ex) (s : x.2.a.free ⊆ vs) (c : ℤ) (v : y.val U e = c * ((x.1.sums x.2.a).val U e - (x.1.sums (spelled i x.2)).val U e)) : prime ∣ (x.1.live vs y).val U e := by
    rcases good U based same i hi x m e he with g | g
    · rw [g vs y s]; exact dvd_zero _
    have : (spelled i x.2).val U e = (x.1.sums x.2.a).val U e := by
      rw [spelled, Ex.val_upTo, ← Int.emod_eq_of_lt g.1 g.2, ← digits_sum]
      exact sum_congr rfl fun j _ => by rw [← cell, ← vals_each]; rfl
    rw [sp, this, sub_self, mul_zero] at v
    simp [Masks.live, fold_zero v]
  refine ⟨fun a m => ?_, nofun, fun r m => ?_⟩
  · change a ∈ [x.1.rule (.add x.2.a (-spelled i x.2)), x.1.rule (.mul 1 (.add x.2.a (-spelled i x.2))), x.1.rule (.mul Sized.live (.add x.2.a (-spelled i x.2)))] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · rw [Masks.rule, if_neg (by simp [head])]
      exact key _ _ (List.subset_append_left ..) 1 (by change _ + -1 * _ = _; ring)
    · exact key _ _ (List.subset_append_left ..) 1 (by change (1 : ℤ) * (_ + -1 * _) = _; ring)
    · exact key _ _ (fun _ m => List.mem_append_right _ (List.mem_append_left _ m)) ((x.1.sums Sized.live).val U e) (by change _ * (_ + -1 * _) = _; ring)
  · obtain rfl := List.mem_singleton.1 m
    simp only [U, k, and_self, if_true]; omega
def sub (R S : Rules) : Bool := R.zero.all (· ∈ S.zero) && R.bits.isEmpty && R.within.all (· ∈ S.within)
theorem hold_sub {R S : Rules} (s : sub R S) (h : S.Hold W) : R.Hold W := fun e he => by
  simp only [sub, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.isEmpty_iff] at s
  exact ⟨fun a m => (h e he).zero a (s.1.1 a m), by rw [s.1.2]; nofun, fun a m => (h e he).within a (s.2 a m)⟩
/-- The other way: a room's rules bound its slack from above too. -/
theorem room_high (h : (q.rules i).Hold W) (hv : ∀ v ∈ q.axes, v.name ≠ 26) (hl : q.limbs ≤ 17) (he : Ok e) (ha : |q.a.val W e| ≤ 2 ^ 126) : q.a.val W e < 128 ^ q.limbs := by
  have z := (h e he).zero _ (.head _)
  have d k (m : k < q.limbs) : 0 ≤ W ⟨.cell, i, q.key⟩ (k :: q.axes.map e) ∧ W ⟨.cell, i, q.key⟩ (k :: q.axes.map e) ≤ 127 := by
    have := (h _ (he.update (v := Nemotron.Axis.limb q.limbs) (i := k) (by simp; omega))).within _ (.head _)
    rwa [vals_each, List.map_cons, update_self, List.map_congr_left (g := e) fun v m => update_of_ne (fun x => hv v m (by simp [x])) ..] at this
  have s : ∀ n ≤ q.limbs, 0 ≤ ∑ k ∈ range n, 128 ^ k * W ⟨.cell, i, q.key⟩ (k :: q.axes.map e) ∧ ∑ k ∈ range n, 128 ^ k * W ⟨.cell, i, q.key⟩ (k :: q.axes.map e) < 128 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro l; have a := ih (by omega); have b := d n l; have p : (0 : ℤ) < 128 ^ n := by positivity
                   rw [sum_range_succ, pow_succ]; constructor <;> nlinarith
  have s := s _ le_rfl; have p : (128 : ℤ) ^ q.limbs ≤ 128 ^ 17 := pow_le_pow_right₀ (by norm_num) hl
  rw [Ex.val_sub, Ex.val_upTo, sum_congr rfl (g := fun k => 128 ^ k * W ⟨.cell, i, q.key⟩ (k :: q.axes.map e)) fun k _ => by rw [← vals_each]; rfl] at z
  have := zero_of_small z (by rw [prime_val]; rw [abs_le] at ha; rw [abs_lt]; omega)
  omega
end Allow.DenseRooms
