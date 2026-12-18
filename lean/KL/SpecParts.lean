-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecParts.lean: the same rules under other names, in smaller rooms, and with an axis of 256 in 4 parts of 64 (functions/menu/rules.py, in_parts). -/
import KL.SpecMask
import KL.Menu
import KL.SpecFed
import KL.SpecPlaced
namespace KL.Spec
deriving instance DecidableEq for Ix, Ex, Cell
open Finset Function
abbrev Stated := Ex × Option (ℤ × ℤ)
def Meets (c : Option (ℤ × ℤ)) (x : ℤ) : Prop := c.elim (prime ∣ x) fun r => r.1 ≤ x ∧ x ≤ r.2
def Rules.claims (R : Rules) : List Stated := R.zero.map (·, none) ++ (R.bits.flatMap (fun q => (List.range q.2).map (q.1.plane ·, some (0, 1))) ++ R.within.map fun q => (.leaf q.1 q.2.1, some q.2.2))
theorem Rules.at_claims {R : Rules} {W e} : R.At W e ↔ ∀ c ∈ R.claims, Meets c.2 (c.1.val W e) := by
  simp only [claims, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range, Meets, Option.elim, Cell.val_plane]
  exact ⟨fun h => ⟨h.1, fun q m k x => by have := h.2 q m k x; omega, h.3⟩, fun h => ⟨h.1, fun q m k x => by have := h.2.1 q m k x; omega, h.2.2⟩⟩
end KL.Spec
namespace KL.Menu
open Finset Function Spec
/-- Whether own keys get a prefix, the own data, the axis in parts with its mask's key, axes with their smaller rooms, and for weights and cells the index that moves with its last entry. -/
structure Parts where
  (own : Bool) (data : List String) (axis : ℕ) (mask : String) (less : List (Var × Var)) (weights : List (String × ℕ × ℕ)) (cells : String → Option (ℕ × ℕ))
namespace Parts
variable (K : Parts)
def flat : Var := ⟨255, K.axis⟩
def part : Var := ⟨3, 95⟩
def group : Var := ⟨63, 96⟩
def parts (i : ℕ) : Mask := ⟨i, K.mask, part, 1⟩
def groups (i : ℕ) : Mask := ⟨i, K.mask ++ "_groups", group, 1⟩
def shared (k : String) : Bool := k.toList.head? ≠ some 'w' ∧ (k ∈ ["stream", "stream/x", "stream/features", "embedded"] ∨ k.startsWith "mask/" ∨ k.startsWith "model/")
def key (kind : Kind) (k : String) : String := if K.own ∧ (if kind = .data then k ∈ K.data else !shared k) then "wide/" ++ k else k
def name (n : Nm) : Nm := ⟨n.kind, n.layer, K.key n.kind n.key⟩
def spot (n : Nm) : Option (ℕ × ℕ) := if n.kind = .weight then K.weights.lookup n.key else if n.kind = .cell then K.cells n.key else none
def split (n : Nm) : Bool := n.kind = .weight ∧ n.key = K.mask ++ "*"
def place (w : Tensors) (i : ℕ) := placed ((K.parts i).live w) ((K.groups i).live w)
def count (w : Tensors) (i : ℕ) := unplaced ((K.parts i).live w) ((K.groups i).live w)
/-- The tensors as the family has them. -/
def see (W : World) : World := fun n l => if K.split n then if l.headD 0 < (K.parts n.layer).live W.weights * (K.groups n.layer).live W.weights then 1 else 0 else match K.spot n with
  | none => W (K.name n) l
  | some (k, t) => if l.getD k 0 ≤ t then W (K.name n) (l.modify k (if t = 255 then K.place W.weights n.layer else id)) else 0
def seen (w : Tensors) : Tensors := (K.see (ofWeights w)).weights
def short (v : Var) : Var := (K.less.find? (·.1 = v)).elim v (·.2)
def ix : Ix → Ix | .on [v] => if v = K.flat then .on [part, group] else .on [K.short v] | x => x
def ex : Ex → Ex
  | .leaf n ixs => if K.split n then (K.parts n.layer).on * (K.groups n.layer).on else .leaf (K.name n) (ixs.map K.ix)
  | .add a b => .add (ex a) (ex b) | .mul a b => .mul (ex a) (ex b)
  | .sum v a => if v = K.flat then .sum part (.sum group (ex a)) else .sum (K.short v) (ex a) | a => a
def cell (t : Cell) : Cell := ⟨K.name t.table, t.ixs.map K.ix⟩
def rules (R : Rules) : Rules := ⟨R.zero.map K.ex, R.bits.map fun q => (K.cell q.1, q.2), R.within.map fun q => (K.name q.1, q.2.1.map K.ix, q.2.2)⟩
def tab (t : Tab) : Tab := ⟨K.cell t.cell, t.width, t.inner.map K.name, K.rules t.own⟩
def ok : Bool := ∀ q ∈ K.less, (q.2.top ≤ q.1.top ∧ q.2.top ≠ 255) ∧ (q.1 ≠ K.flat ∧ q.2 ≠ part ∧ q.2 ≠ group) ∧ ∀ r ∈ K.less, r.1 = q.1 ↔ r.2 = q.2
def plain (u : Var) : Bool := (u ≠ K.flat ∧ u ≠ part ∧ u ≠ group) ∧ ∀ q ∈ K.less, u ≠ q.1 ∧ u ≠ q.2
def still : Ix → Bool | .on vs => vs.all K.plain | _ => true
def along (f : Var → Bool) : ℕ → List Ix → Bool | 0, .on [v] :: l => f v ∧ l.all K.still | k + 1, x :: l => K.still x ∧ along f k l | _, _ => false
/-- It is 0 where v is past t, by weights alone or by any tensors. -/
def nil (any : Bool) (v : Var) (t : ℕ) : Ex → Bool
  | .leaf n ixs => ¬K.split n ∧ (any ∨ n.kind = .weight) ∧ (K.spot n).any fun q => q.2 = t ∧ (match ixs[q.1]? with | some (Ix.on [u]) => u = v | _ => false : Bool)
  | .add a b => nil any v t a ∧ nil any v t b | .mul a b => nil any v t a ∨ nil any v t b | .sum u a => u ≠ v ∧ nil any v t a | .num c => c = 0 | _ => false
variable (has : ℕ → Bool) (i : ℕ)
def fit : Ex → Bool
  | .leaf n ixs => if K.split n then (n.layer = i ∧ has i) ∧ (match ixs with | [.on [v]] => v = K.flat | _ => false : Bool) else
    (K.spot n).elim (ixs.all K.still) fun q => K.along (fun v => if q.2 = 255 then v = K.flat ∧ n.layer = i else ∃ r ∈ K.less, r.1 = v ∧ r.2.top = q.2) q.1 ixs
  | .add a b | .mul a b => fit a ∧ fit b | .tie a b => (a.vars ++ b.vars).all K.plain | .num _ => true
  | .sum v a => fit a ∧ (v = K.flat ∨ K.plain v ∨ ∃ r ∈ K.less, r.1 = v ∧ K.nil false v r.2.top a)
/-- Untrusted. -/
def layer : Ex → ℕ | .leaf n _ => if K.split n ∨ (K.spot n).any (·.2 = 255) then n.layer else 0 | .add a b | .mul a b => max (layer a) (layer b) | .sum _ a => layer a | _ => 0
def whole (R : Rules) : Bool := ∀ n ∈ R.bits.map (·.1.table) ++ R.within.map (·.1), ¬K.split n
def takes (R : Rules) : Bool := K.whole R ∧ R.claims.all fun c => let free := c.1.free; K.fit has (K.layer c.1) c.1 ∧ ∀ q ∈ K.less, q.1 ∈ free → K.nil true q.1 q.2.top c.1 ∧ ∀ r ∈ c.2, r.1 ≤ 0 ∧ 0 ≤ r.2
/-- What is 0 past the live entries is so past the live parts, and past the live groups. -/
def halves (R : Rules) : Rules := { zero := R.zero.flatMap fun
  | .add (.leaf n l) (.mul (.num (-1)) (.mul (.leaf n' l') (.leaf m _))) => if K.split m ∧ has m.layer ∧ n' = n ∧ l' = l then let x := K.ex (.leaf n l); [x - x * (K.parts m.layer).on, x - x * (K.groups m.layer).on] else [] | _ => [] }
def Alive (n : Nm) (l : List ℕ) : Prop := ∀ q ∈ K.spot n, l.getD q.1 0 ≤ q.2
/-- U is what is seen of W, but for dead entries of cells. -/
def Shows (W U : World) : Prop := (∀ n l, n.kind = .weight ∨ K.Alive n l → U n l = K.see W n l) ∧ ∀ i, has i → (K.parts i).Runs W.weights ∧ (K.groups i).Runs W.weights
structure Beside (w : Tensors) (e e' : Env) : Prop where
  flat : e' K.flat < 256 ∧ e group < 64 ∧ K.place w i (e' K.flat) = 64 * e part + e group
  less : ∀ q ∈ K.less, e' q.1 = e q.2 ∧ e q.2 ≤ q.2.top
  plain : ∀ u, K.plain u → e' u = e u
variable {K has i} {W U : World} {w : Tensors} {e e' : Env} {R : Rules}
theorem perm (w i) {j} (h : j < 256) : (K.place w i j < 256 ∧ K.count w i j < 256) ∧ (K.count w i (K.place w i j) = j ∧ K.place w i (K.count w i j) = j) ∧
    (j < (K.parts i).live w * (K.groups i).live w ↔ K.place w i j / 64 < (K.parts i).live w ∧ K.place w i j % 64 < (K.groups i).live w) :=
  placed_ok _ (Nat.lt_succ_of_le ((card_filter_le ..).trans_eq (card_range _))) _ (Nat.lt_succ_of_le ((card_filter_le ..).trans_eq (card_range _))) j h
theorem to_plain {u} (h : ∀ q ∈ K.less, u ≠ q.1) : K.short u = u := by rw [short, List.find?_eq_none.2 fun q m x => h q m (of_decide_eq_true x).symm]; rfl
theorem to_cases (u) : K.short u = u ∧ (∀ q ∈ K.less, u ≠ q.1) ∨ (u, K.short u) ∈ K.less := by
  unfold short; cases c : K.less.find? (·.1 = u)
  exacts [.inl ⟨rfl, fun q m x => List.find?_eq_none.1 c q m (decide_eq_true x.symm)⟩, .inr (by have := List.find?_some c; obtain rfl := of_decide_eq_true this; exact List.mem_of_find?_eq_some c)]
theorem to_less (k : K.ok) {q} (m : q ∈ K.less) : K.short q.1 = q.2 := (to_cases q.1).elim (fun h => (h.2 q m rfl).elim) fun h => ((of_decide_eq_true k q m).2.2 _ h).1 rfl
theorem val_nil {any : Bool} {v t} (h : ∀ n l, any ∨ n.kind = .weight → U n l = K.see W n l) : ∀ (a : Ex) {e}, K.nil any v t a → t < e v → a.val U e = 0
  | .num _, _, c, _ => of_decide_eq_true c
  | .tie .., _, c, _ => nomatch c
  | .add a b, _, c, d => by rw [Ex.val, val_nil h a (of_decide_eq_true c).1 d, val_nil h b (of_decide_eq_true c).2 d]; rfl
  | .mul a b, _, c, d => mul_eq_zero.2 ((of_decide_eq_true c).imp (val_nil h a · d) (val_nil h b · d))
  | .sum u a, _, c, d => sum_eq_zero fun _ _ => val_nil h a (of_decide_eq_true c).2 (by rwa [update_of_ne (of_decide_eq_true c).1.symm])
  | .leaf n ixs, e, c, d => by
    obtain ⟨s, k, c⟩ := of_decide_eq_true c
    obtain ⟨⟨j, _⟩, x, c⟩ := (Option.any_eq_true ..).1 c
    obtain ⟨rfl, y⟩ := of_decide_eq_true c
    split at y; swap; · cases y
    obtain rfl := of_decide_eq_true y
    rw [Ex.val, h _ _ k, see, if_neg s, x]; exact if_neg (by simp_all [vals])
theorem val_still (b : K.Beside i w e e') : ∀ {x}, K.still x → (K.ix x).val e = x.val e'
  | .num _, _ => rfl
  | .on vs, c => by
    have p := List.all_eq_true.1 c
    rw [show K.ix (.on vs) = .on vs by
      unfold ix; split; swap; · rfl
      rename_i v x; cases x; have := of_decide_eq_true (p v (.head _)); rw [if_neg this.1.1, to_plain fun q m => (this.2 q m).1]]
    exact Aff.congr _ fun v m => (b.plain v (p v (by simpa [radix_vars'] using m))).symm
theorem vals_still (b : K.Beside i w e e') {l : List Ix} (c : l.all K.still) : vals e (l.map K.ix) = vals e' l := (List.map_map ..).trans (List.map_congr_left fun x m => val_still b (List.all_eq_true.1 c x m))
theorem vals_along (b : K.Beside i w e e') {f s t} (h : ∀ v, f v → e' v ≤ t ∧ (K.ix (.on [v])).val e = s (e' v)) : ∀ {k l}, K.along f k l → (vals e' l).getD k 0 ≤ t ∧ vals e (l.map K.ix) = (vals e' l).modify k s
  | 0, .on [v] :: l, c => by have c := of_decide_eq_true c; simp [h v c.1, vals_still b c.2]
  | k + 1, x :: l, c => by rw [along] at c; have c := of_decide_eq_true c; have := vals_along b h c.2; simpa [val_still b c.1] using this
  | 0, .on [] :: _, c | 0, .on (_ :: _ :: _) :: _, c | 0, .num _ :: _, c | 0, [], c | _ + 1, [], c => nomatch c
variable (k : K.ok) (S : K.Shows has W U)
include k S
theorem val_ex : ∀ (a : Ex) {e e'}, K.fit has i a → K.Beside i W.weights e e' → (K.ex a).val W e = a.val U e'
  | .num _, _, _, _, _ => rfl
  | .tie x y, _, _, c, b => by
    have p := List.forall_mem_append.1 (List.all_eq_true.1 c)
    simp only [ex, Ex.val, x.congr fun v m => b.plain v (p.1 v m), y.congr fun v m => b.plain v (p.2 v m)]
  | .add x y, _, _, c, b | .mul x y, _, _, c, b => by simp only [ex, Ex.val, val_ex x (of_decide_eq_true c).1 b, val_ex y (of_decide_eq_true c).2 b]
  | .leaf n ixs, e, e', c, b => by
    unfold fit at c; rw [ex]; split_ifs at c ⊢ with s
    · obtain ⟨⟨rfl, a⟩, g⟩ := of_decide_eq_true c
      split at g; swap; · cases g
      obtain rfl := of_decide_eq_true g
      obtain ⟨x, y, z⟩ := b.flat; have p := perm (K := K) W.weights n.layer x
      rw [z, show (64 * e part + e group) / 64 = e part by omega, show (64 * e part + e group) % 64 = e group by omega] at p
      rw [Ex.val_leaf, S.1 _ _ (.inl (of_decide_eq_true s).1), see, if_pos s, Ex.val_mul, Mask.on, Mask.on, Ex.val_leaf, Ex.val_leaf]
      simp only [vals_cons, vals_nil, Ix.val_one, List.headD_cons, p.2.2]
      refine (congrArg₂ _ ((S.2 _ a).1.2 (e part) (show _ ≤ 3 by omega)) ((S.2 _ a).2.2 (e group) (show _ ≤ 63 by omega))).trans ?_
      rw [ite_and]; split_ifs <;> rfl
    obtain x | ⟨⟨j, t⟩, x⟩ := (K.spot n).eq_none_or_eq_some <;> rw [x] at c
    · rw [Ex.val_leaf, Ex.val_leaf, S.1 _ _ (.inr (by simp [Alive, x])), see, if_neg s, x, vals_still b c]
    have := vals_along b (t := t) (s := if t = 255 then K.place W.weights n.layer else id) (fun v u => ?_) c
    · rw [Ex.val_leaf, Ex.val_leaf, S.1 _ _ (.inr (by simpa [Alive, x] using this.1)), see, if_neg s, x, this.2]; exact (if_pos this.1).symm
    dsimp only at u; split_ifs at u ⊢ with y
    · obtain ⟨rfl, rfl⟩ := of_decide_eq_true u; have := b.flat; exact ⟨by omega, by simp [ix, this.2.2, Ix.val, group]⟩
    · obtain ⟨r, m, rfl, rfl⟩ := of_decide_eq_true u; simp [ix, (of_decide_eq_true k r m).2.1.1, to_less k m, b.less r m]
  | .sum v a, e, e', c', b => by
    obtain ⟨c, rfl | p | ⟨r, m, rfl, z⟩⟩ := of_decide_eq_true c'
    · rw [ex, if_pos rfl, Ex.val_sum, Ex.val_sum K.flat, ← sum_nbij' (s := range 256) (t := range (K.flat.top + 1)) (K.count W.weights i) (K.place W.weights i) (fun j m => mem_range.2 (perm _ _ (mem_range.1 m)).1.2)
        (fun j m => mem_range.2 (perm _ _ (mem_range.1 m)).1.1) (fun j m => (perm _ _ (mem_range.1 m)).2.1.2) (fun j m => (perm _ _ (mem_range.1 m)).2.1.1) fun _ _ => rfl, show 256 = 4 * 64 from rfl, sum_range_mul]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => val_ex a c ⟨?_, fun q m => ?_, fun u p => ?_⟩
      · have := mem_range.1 hx; have := mem_range.1 hy; have p := perm (K := K) W.weights i (j := 64 * x + y) (by omega)
        simp [p, update_of_ne (show part ≠ group by decide), this]
      · simpa [(of_decide_eq_true k q m).2.1] using b.less q m
      · simpa [(of_decide_eq_true p).1] using b.plain u p
    · have p' := of_decide_eq_true p
      rw [ex, if_neg p'.1.1, to_plain fun q m => (p'.2 q m).1]
      refine sum_congr rfl fun j _ => val_ex a c ⟨by simpa [p'.1.1.symm, p'.1.2.1.symm, p'.1.2.2.symm] using b.flat, fun q m => by simpa [(p'.2 q m).1.symm, (p'.2 q m).2.symm] using b.less q m, fun u x => ?_⟩
      by_cases y : u = v <;> simp [y, b.plain u x]
    have o := of_decide_eq_true k r m
    rw [ex, if_neg o.2.1.1, to_less k m, Ex.val_sum, Ex.val_sum, ← sum_subset (range_mono (Nat.succ_le_succ o.1.1)) fun j _ n => val_nil (any := false) (fun n l y => S.1 n l (y.elim nofun .inl)) a z (by simpa using n)]
    refine sum_congr rfl fun j hj => val_ex a c ⟨by simpa [o.2.1.1.symm, o.2.1.2.1.symm, o.2.1.2.2.symm] using b.flat, fun q x => ?_, fun u x => by simpa [(of_decide_eq_true x).2 r m] using b.plain u x⟩
    by_cases y : q.1 = r.1
    · simpa [y, (o.2.2 q x).1 y, Nat.lt_succ_iff] using hj
    · simpa [y, mt (o.2.2 q x).2 y] using b.less q x
omit S
theorem lift (w i) (he : Ok e) : ∃ e', Ok e' ∧ K.Beside i w e e' := by
  have a : e part ≤ 3 := he _; have b : e group ≤ 63 := he _; have p := perm (K := K) w i (j := 64 * e part + e group) (by omega)
  refine ⟨fun v => if v = K.flat then K.count w i (64 * e part + e group) else e (K.short v), fun v => ?_, by simp [p]; omega, fun q m => by simp [(of_decide_eq_true k q m).2.1.1, to_less k m, he q.2],
    fun u x => by have := of_decide_eq_true x; simp [this.1.1, to_plain fun q m => (this.2 q m).1]⟩
  dsimp only; split_ifs with c; · exact c ▸ Nat.le_of_lt_succ p.1.2
  exact (he _).trans ((to_cases v).elim (·.1.symm ▸ le_rfl) fun m => (of_decide_eq_true k _ m).1.1)
theorem lower (w i) (he : Ok e') : ∃ e, Ok e ∧ K.Beside i w e fun v => min (e' v) (K.short v).top := by
  have a : e' K.flat ≤ 255 := he _; have p := perm (K := K) w i (Nat.lt_succ_of_le a)
  refine ⟨fun u => if u = part then K.place w i (e' K.flat) / 64 else if u = group then K.place w i (e' K.flat) % 64 else min (e' ((K.less.find? (·.2 = u)).elim u (·.1))) u.top, fun v => ?_, ?_, fun q m => ?_, fun u x => ?_⟩
  · dsimp only; split_ifs with x y; exacts [x ▸ show _ ≤ 3 by omega, y ▸ show _ ≤ 63 by omega, min_le_right ..]
  · rw [to_plain fun q m => (of_decide_eq_true k q m).2.1.1.symm, min_eq_left (he _), if_neg (by decide), if_pos rfl, if_pos rfl]; omega
  · have o := of_decide_eq_true k q m
    cases c : K.less.find? (·.2 = q.2); · exact (List.find?_eq_none.1 c q m (by simp)).elim
    simp [o.2.1, to_less k m, (o.2.2 _ (List.mem_of_find?_eq_some c)).2 (by simpa using List.find?_some c)]
  · have := of_decide_eq_true x
    rw [to_plain fun q m => (this.2 q m).1, if_neg this.1.2.1, if_neg this.1.2.2, List.find?_eq_none.2 fun q m y => (this.2 q m).2 (of_decide_eq_true y).symm]; rfl
omit k in
theorem at_rules (c : K.whole R) : (K.rules R).At W e ↔ ∀ c ∈ R.claims, Meets c.2 ((K.ex c.1).val W e) := by
  simp only [whole, decide_eq_true_eq, List.forall_mem_append, List.forall_mem_map] at c
  simp only [Rules.at_claims, Rules.claims, rules, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap]
  exact and_congr_right' (and_congr (forall₂_congr fun q m => by simp only [Cell.plane, ex, if_neg (c.1 q m)]; rfl) (forall₂_congr fun q m => by rw [ex, if_neg (c.2 q m)]))
/-- **The rules in parts give the family's own**, -/
theorem hold (S : K.Shows has W (K.see W)) (c : K.takes has R) (h : (K.rules R).Hold W) : R.Hold (K.see W) := fun e' he => Rules.at_claims.2 fun a m => by
  obtain ⟨x, c⟩ := of_decide_eq_true c; obtain ⟨f, z⟩ := of_decide_eq_true (List.all_eq_true.1 c a m)
  by_cases d : ∀ v ∈ a.1.free, e' v ≤ (K.short v).top
  · obtain ⟨e, ok, b⟩ := lower k W.weights (K.layer a.1) he
    rw [← a.1.val_free fun v u => min_eq_left (d v u), ← val_ex k S _ f b]; exact (at_rules x).1 (h e ok) a m
  obtain ⟨v, u, d⟩ : ∃ v ∈ a.1.free, (K.short v).top < e' v := by simpa using d
  have z := z _ ((to_cases v).resolve_left fun y => (he v).not_gt (by rwa [y.1] at d)) u
  rw [val_nil (fun _ _ _ => rfl) _ z.1 d]; obtain ⟨_, _ | r⟩ := a; exacts [dvd_zero _, z.2 r rfl]
/-- and follow from them. -/
theorem back (S : K.Shows has W U) (c : K.takes has R) (h : R.Hold U) : (K.rules R).Hold W := fun e he => (at_rules (of_decide_eq_true c).1).2 fun a m => by
  obtain ⟨e', ok, b⟩ := lift k W.weights (K.layer a.1) he
  rw [val_ex k S _ (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true c).2 a m)).1 b]; exact Rules.at_claims.1 (h e' ok) a m
theorem val_plain (S : K.Shows has W U) {a : Ex} (c : K.fit has 0 a ∧ (a.free ++ (K.ex a).free).all K.plain) (e) : (K.ex a).val W e = a.val U e := by
  have p := List.forall_mem_append.1 (List.all_eq_true.1 c.2); have z := perm (K := K) W.weights 0 (j := 0) (by decide)
  have n (q) (m : q ∈ K.less) : ¬K.plain q.1 ∧ ¬K.plain q.2 := ⟨fun x => ((of_decide_eq_true x).2 q m).1 rfl, fun x => ((of_decide_eq_true x).2 q m).2 rfl⟩
  rw [Ex.val_free _ (e' := fun v => if K.plain v then e v else 0) fun v m => (if_pos (p.2 v m)).symm, val_ex k S a (e' := fun v => if v = K.flat then K.count W.weights 0 0 else if K.plain v then e v else 0) c.1
    ⟨by simp [plain, z], fun q m => by simp [n q m, (of_decide_eq_true k q m).2.1.1], fun u x => if_neg (of_decide_eq_true x).1.1⟩]
  exact a.val_free fun v m => (if_neg (of_decide_eq_true (p.1 v m)).1.1).trans (if_pos (p.1 v m))
omit k
theorem halved (S : K.Shows has W U) (h : (K.rules R).Hold W) : (K.halves has R).Hold W := fun e he => ⟨List.forall_mem_flatMap.2 fun a m => by
  have z := (h e he).zero _ (List.mem_map_of_mem m)
  split; swap; · nofun
  split_ifs with c; swap; · nofun
  obtain ⟨s, c, rfl, rfl⟩ := c
  have b {q : Mask} (r : q.Runs W.weights) : q.on.val W e = 0 ∨ q.on.val W e = 1 := by rw [show q.on.val W e = _ from (by simp [Mask.on] : _ = W q.name [e q.axis]).trans (r.2 _ (he _))]; split <;> simp
  change prime ∣ (K.ex (.leaf ..) - K.ex (.leaf ..) * if _ then _ else _).val W e at z
  rw [if_pos s] at z; generalize K.ex _ = x at z ⊢; clear m
  rcases b (S.2 _ c).1 with x | x <;> rcases b (S.2 _ c).2 with y | y <;> simp_all, nofun, nofun⟩
theorem key_inj : Injective (K.key .cell) := fun a b h => by
  have n {a b} (s : ¬(K.own ∧ !shared b)) (o : K.own) (h : "wide/" ++ a = b) : False := by subst h; simp [shared, o] at s
  simp only [key, reduceCtorEq, if_false] at h; split_ifs at h with x y y
  exacts [(String.append_right_inj _).1 h, (n y x.1 h).elim, (n x y.1 h.symm).elim, h]
theorem small (h : ∀ n l, 2 * |W n l| < prime) (n l) : 2 * |K.see W n l| < prime := by unfold see; (repeat' split) <;> first | exact h .. | decide
def renamed (K : Parts) (D : Data) : Data := D.map fun q => (K.name q.1, q.2)
theorem see_data {n} (d : n.kind = .data) : K.see W n = W (K.name n) := funext fun l => by simp [see, split, spot, d]
/-- Values for the cells, from those of the family. -/
theorem fills {keys} {Q Q' : World → Prop} (w) (h : Fills (Keyed keys) Q) (f : ∀ W U : World, W.weights = w → (∀ n l, n.kind = .weight ∨ K.Alive n l → U n l = K.see W n l) → ((∀ n l, 2 * |W n l| < prime) → ∀ n l, 2 * |U n l| < prime) → Q U → Q' W) :
    Fills (Keyed (keys.map (K.key .cell))) fun W => W.weights = w → Q' W := by
  classical
  obtain ⟨V, s, h⟩ := h
  refine ⟨fun m l => let n := ⟨.cell, m.layer, invFun (K.key .cell) m.key⟩; V n ((K.spot n).elim l fun q => l.modify q.1 (if q.2 = 255 then K.count w m.layer else id)), fun _ _ => s .., fun W a r =>
    f W (fun n => if Keyed keys n then V n else K.see W n) r (fun n l u => ?_) (fun x n l => by split_ifs; exacts [s .., small x ..]) (h _ fun _ m => if_pos m)⟩
  split_ifs with c; swap; · rfl
  obtain ⟨_, i, x⟩ := n; obtain ⟨⟨⟩, c⟩ := c
  rw [see, if_neg (by simp [split]), a _ ⟨rfl, List.mem_map_of_mem c⟩]
  simp only [name, leftInverse_invFun key_inj x]
  obtain y | ⟨⟨j, t⟩, y⟩ := (K.spot ⟨.cell, i, x⟩).eq_none_or_eq_some <;> rw [y]; · rfl
  have := u.resolve_left nofun _ y
  refine .trans (congrArg _ (List.ext_getElem (by simp) fun z p _ => ?_)) (if_pos this).symm
  simp only [Option.elim, List.getElem_modify]; split_ifs with g o <;> try rfl
  subst g o r; exact (perm _ _ (by simpa [p, Nat.lt_succ_iff] using this)).2.1.1.symm
end Parts
end KL.Menu
