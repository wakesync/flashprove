-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.SurveyFiled
/- The test that a tensor of the normal form reads what a sight says. -/
set_option linter.unusedSectionVars false
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
open scoped Ev
def even (a : Aff) : Aff := Site.down ⟨a.c, a.ms.filter fun m => !Nat.beq (m.1 * m.2.top) 0⟩
def equal (a b : Aff) : Bool := even a = even b
/-- Quotient and rest. -/
def parted (n : ℕ) (a : Aff) : Option (Aff × Aff) := let low : Aff := ⟨a.c % n, a.ms.filter fun m => !Nat.beq (m.1 % n) 0⟩
  bif Nat.blt low.most n then some (⟨a.c / n, (a.ms.filter fun m => Nat.beq (m.1 % n) 0).map fun m => (m.1 / n, m.2)⟩, low) else none
def Num.aff (ds : List Aff) : Num → Option Aff
  | digit j => ds.getD j (KL.num 0) | num c => KL.num c | add a b => (a.aff ds).bind fun x => (b.aff ds).map x.add
  | mul c a => (a.aff ds).map (.scale c) | div a c => ((a.aff ds).bind (parted c)).map (·.1) | mod a c => ((a.aff ds).bind (parted c)).map (·.2)
def Num.is (ds : List Aff) (x : Num) (a : Aff) : Bool := (x.aff ds).any (equal a)
/-- Untrusted: a run of variables for each size. -/
def runsOf : List ℕ → List Var → List (List Var)
  | [], _ => []
  | n :: ns, vs => let k := ((vs.scanl (fun x v => x * (v.top + 1)) 1).takeWhile (Nat.blt · n)).length; vs.take k :: runsOf ns (vs.drop k)
def heads : List (List ℕ) → List Aff → List (List Var) → Bool
  | g :: l, ds, vs :: l' => equal (radix vs) ((ds.zip g).foldl (fun high d => (high.scale d.2).add d.1) (num 0)) && heads l (ds.drop g.length) l'
  | [], _, [] => true | _, _, _ => false
def spotOf (t : Term) : Option (ℤ × Spot) := match t.fs.reverse with
  | (.leaf i, [a, b]) :: l => if i = wts then some (t.coef, ⟨t.bound, l.reverse, [], a, b, none⟩) else none | _ => none
/-- The digits where the ties hold. -/
def untied (ds : List Aff) (s : Spot) : Option (Num × ℕ) → Option (List Aff)
  | some z => match s.bound, s.ties with
    | [], [(.tie 0, [a, b])] => if z.1.is ds a ∧ b = num z.2 ∨ z.1.is ds b ∧ a = num z.2 then some ds else none | _, _ => none
  | none => match s.ties with
    | [] => if s.bound = [] then some ds else none
    | [(.tie 0, [⟨0, [(1, v)]⟩, a])] => if a = radix s.bound.reverse ∧ v.top < volume (tops s.bound.reverse) ∧ v.name < 2 ^ 50 ∧
        rising (·.name) (·.name) (2 ^ 50) s.bound then some (ds.map (.sub (update var v a))) else none
    | _ => none
namespace Site
variable (C : Site)
/-- A mask that is 1 if these are. -/
def under (ms : List Aff) (a : Aff) : Bool := (C.find a).any fun g => ms.any fun m => Nat.ble a.c m.c && (Nat.ble m.most (g.c + g.top) && a.ms.isSublist m.ms)
def gate : Factor → Option Aff | (.leaf _, [a, b]) => if b = num C.row then some (even a) else none | _ => none
def lies (ds : List Aff) (s : Spot) : Where → Bool
  | .at c r => s.tile.isNone && (c.is ds s.a && r.is ds s.b)
  | .tiled Y n bits card place word => s.tile.any fun q => C.regions[q.1]?.any fun R =>
    ([R.tree, R.each, R.first, R.rows, R.span, R.high, R.hot, R.number, q.2.1, q.2.2.length] =
      [Y.tree, Y.each, Y.first, Y.rows, 512 * 2 ^ Y.tile, Y.high, Y.hot, Y.number, n, bits] ∧
      0 < R.rows ∧ 0 < R.high ∧ R.first + R.rows ≤ 8 * R.each ∧ n < R.shapes.length) ∧
    (q.2.2.all (Nat.ble ·.most 1) ∧ (varsOf ((.tie 0, s.a :: s.b :: q.2.2) :: (s.ties ++ s.masks))).all (Nat.blt ·.name (2 ^ 55))) ∧
    card.is ds s.a ∧ (place.div (2 ^ Y.tile)).is ds (spelled q.2.2) ∧ (Num.add (.mul 512 (place.mod (2 ^ Y.tile))) word).is ds s.b
def part (ds ms : List Aff) (s : ℤ × Spot) (q : ℕ × Option (Num × ℕ) × Where) : Bool := s.1 = q.1 ∧
  (s.2.masks.mapM C.gate).any (fun own => own.all (C.under ms) && ms.all (C.under own)) ∧ (untied ds s.2 q.2.1).any (C.lies · s.2 q.2.2)
def parts (ds ms : List Aff) : List (ℤ × Spot) → List (ℕ × Option (Num × ℕ) × Where) → Bool
  | s :: l, q :: l' => C.part ds ms s q && parts ds ms l l' | [], [] => true | _, _ => false
def sees (x : Sight) : Bool := (C.look x.n).any fun y => let runs := runsOf x.groups.flatten (y.groups.flatten.filter (!Nat.beq ·.top 0)); let ds := runs.map radix
  (x.n.key ≠ "tidy" ∧ runs.map (volume <| tops ·) = x.groups.flatten ∧ rising (·.name) (·.name) 0 (runs.flatten ++ [⟨0, 2 ^ 50⟩])) ∧ heads x.groups ds y.groups ∧
  (x.masks.mapM (Num.aff ds)).any fun ms => (y.body.mapM spotOf).any fun l => C.parts ds (ms.map even) (y.spots.map (·.2) ++ l) x.parts
end Site

variable {p : ℕ} [Big p] [_root_.Fact p.Prime] {C : Site} {S : Survey} {u : List ℕ → ZMod p} {e : Env} {a b : Aff} {ds ms : List Aff} {s : Spot} (he : Ok e)
local notation "σ" => fun _ : ℕ => u
include he
theorem even_val : (even a).val e = a.val e := by
  rw [even, Site.down_val]; obtain ⟨c, l⟩ := a; simp only [Aff.val, add_right_inj]
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [List.filter_cons]; split_ifs with h; · simp only [List.map_cons, List.sum_cons, ih]
    have := Nat.mul_le_mul_left m.1 (he m.2); simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false, Nat.beq_eq] at h
    rw [ih, List.map_cons, List.sum_cons]; omega
theorem equal_val (h : equal a b) : a.val e = b.val e := by rw [← even_val he, of_decide_eq_true h, even_val he]
theorem parted_val {n q} (h : parted n a = some q) : q.1.val e = a.val e / n ∧ q.2.val e = a.val e % n := by
  rw [parted, Bool.cond_eq_ite, Option.ite_none_right_eq_some, Nat.blt_eq] at h; obtain ⟨lt, ⟨⟩⟩ := h
  replace lt := (Aff.val_le he _).trans_lt lt
  refine ((Nat.div_mod_unique (Nat.zero_lt_of_lt lt)).2 ⟨?_, lt⟩).imp .symm .symm
  clear lt; obtain ⟨c, l⟩ := a; simp only [Aff.val]
  induction l with
  | nil => simpa using Nat.mod_add_div c n
  | cons m l ih =>
    by_cases h : m.1 % n = 0
    · have := congrArg (· * e m.2) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h))
      rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h])]; simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc] at *; omega
    · rw [List.filter_cons_of_pos (by simpa [← Bool.not_eq_true] using h), List.filter_cons_of_neg (by simpa using h)]; simp only [List.map_cons, List.sum_cons] at *; omega
theorem aff_val : ∀ {x : Num} {a}, x.aff ds = some a → a.val e = x.val (ds.map (Aff.val e)) := by
  intro x; induction x <;> simp only [Num.aff, Num.val, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq]
  · rintro _ rfl; exact (List.getD_map (f := Aff.val e) (d := num 0) ..).symm
  · rintro _ rfl; exact val_num ..
  · rename_i i j; rintro _ ⟨_, x, _, y, rfl⟩; rw [Aff.val_add, i x, j y]
  · rename_i i; rintro _ ⟨_, x, rfl⟩; rw [Aff.val_scale, i x]
  · rename_i i; rintro _ ⟨_, ⟨_, x, y⟩, rfl⟩; rw [(parted_val he y).1, i x]
  · rename_i i; rintro _ ⟨_, ⟨_, x, y⟩, rfl⟩; rw [(parted_val he y).2, i x]
theorem is_val {x : Num} (h : x.is ds a) : a.val e = x.val (ds.map (Aff.val e)) :=
  let ⟨_, k, h⟩ := (Option.any_eq_true ..).1 h; (equal_val he h).trans (aff_val he k)
theorem heads_val : ∀ {l ds gs}, heads l ds gs → (gs.map radix).map (Aff.val e) = spelt l (ds.map (Aff.val e))
  | [], _, [], _ => rfl
  | g :: l, ds, vs :: gs, h => by
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 h
    rw [List.map_cons, List.map_cons, heads_val y, equal_val he x, spelt, List.map_drop, List.zip_map_left, List.foldl_map]
    exact congrArg (· :: _) (List.foldl_hom (Aff.val e) (init := num 0) (by simp)).symm
theorem label_val : ∀ {ds : List Aff} (g : ℕ → ℕ → ZMod p) {f : ℕ → Aff → Factor}, ds.all (Nat.ble ·.most 1) → ∀ {y}, (∀ k, ∀ d ∈ ds, prodF σ 0 [f k d] y = g k (d.val e)) →
    prodF σ 0 (ds.mapIdx f) y = ∏ b ∈ range ds.length, g b ((spelled ds).val e / 2 ^ b % 2)
  | [], _, _, _, _, _ => rfl
  | d :: ds, g, f, h, y, k => by
    obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 h; have := (d.val_le he).trans (Nat.le_of_ble_eq_true h)
    rw [List.mapIdx_cons, ← List.singleton_append, prodF_append, k 0 d (.head _), label_val (g <| · + 1) h' fun j x m => k _ x (.tail _ m), List.length_cons, prod_range_succ', mul_comm, spelled_cons]
    simp only [pow_succ', ← Nat.div_div_eq_div_mul, pow_zero, Nat.div_one]
    rw [show (d.val e + 2 * _) / 2 = (spelled ds).val e by omega, show (d.val e + 2 * _) % 2 = d.val e by omega]
omit he in
theorem lies_val {c : ℤ} {x} (W : C.W = 2 ^ 25) (h : C.lies ds s x) (he : Ok e) :
    (C.H.term c s).val σ 0 e = c * sumOver s.bound (fun y => prodF σ 0 (s.ties ++ s.masks) y * x.val C.row u (ds.map (Aff.val y))) e := by
  unfold Plan.term; cases x with
  | «at» c r =>
    simp only [Site.lies, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [Plan.tiled, h.1, Option.bind_none, Term.val]
    exact congrArg _ (sumOver_congr _ he fun y hy _ => by simp [Where.val, ← is_val hy h.2.1, ← is_val hy h.2.2, mul_assoc])
  | tiled Y n bits card place word =>
    simp only [Site.lies, Option.any_eq_true, decide_eq_true_eq, List.cons.injEq, varsOf_cons, List.all_append, Bool.and_eq_true] at h
    obtain ⟨⟨i, n, bs⟩, t, R, m, ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8, rfl, rfl, -⟩, r, h, f, lt⟩, ⟨one, low, low'⟩, A, B, D⟩ := h
    simp only [List.all_eq_true, Nat.blt_eq, List.forall_mem_flatMap] at low low'
    rw [show C.H.tiled s = some (R, R.shapes[n], n, bs) by simp [Plan.tiled, t, Site.H, m, lt]]
    simp only [Term.val, sumOver_append, prodF_append_fun (s.ties ++ s.masks)]
    refine congrArg _ (sumOver_congr _ he fun y hy _ => ?_)
    rw [sumOver_mul_left _ _ _ _ fun z k => prodF_env _ fun v j => k v fun q => (low' v j).not_ge (by clear j; revert v; simp [Region.row, Region.along, Region.deal, fresh])]
    refine congrArg _ ?_
    have far {d} (j : d ∈ s.a :: s.b :: bs) {t k} : fresh t k ∉ d.vars := fun q => (low d j _ q).not_ge (Nat.le_add_right ..)
    have B := is_val hy B; have D := is_val hy D; simp only [Num.val] at B D
    simp only [Where.val, Yard.tiles, sum_range_mul, ← e4, ← e6, Region.deal, sumOver_cons, sumOver_nil, Region.row, Region.along, ← is_val hy A, ← B,
      show ∀ t k, (fresh t k).top = t from fun _ _ => rfl, Nat.sub_add_cancel r, Nat.sub_add_cancel h, Nat.sub_add_cancel (show 1 ≤ R.each by omega)]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    rw [← if_pos (mem_range.2 (show R.first + i < 8 * R.each by omega)) (t := _ * _) (e := 0), ← sum_ite_eq _ _ fun _ => _ * _, sum_range_mul]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    generalize hz : update (β := fun _ => ℕ) _ (fresh _ 4) l = z
    have val {d} (j : d ∈ s.a :: s.b :: bs) : d.val z = d.val y := by simp only [← hz, d.val_update (far j)]
    obtain ⟨z1, z2, z3, z4⟩ : z R.row = i ∧ z R.along = j ∧ z (fresh 7 3) = k ∧ z (fresh (R.each - 1) 4) = l := by simp [← hz, Region.row, Region.along, fresh]
    have tile : R.tile.val z = R.high * i + j := by simp [Region.tile, Aff.val, z1, z2]
    rw [prodF_append, Region.label, prodF_cons, label_val hy (Y.digit C.row u · · (R.high * i + j)) one fun k d m => by
      simp [Region.numberAt, Marks.word, Yard.digit, val (.tail _ (.tail _ m)), tile, Region.tiles, Yard.tiles, ← e4, ← e6, e8, add_assoc, Site.H, Site.M]]
    simp only [Region.entry, prodF_cons, prodF_nil, List.map_cons, List.map_nil, Head.val_tie, Head.val_leaf, Aff.val_add, Aff.val_scale, val_shift, val (.head _), val (.tail _ (.head _)),
      Region.hotAt, Marks.word, val_num, tile, Yard.holds, Yard.hotAt, Yard.cell, D, z1]
    simp only [Aff.val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z2, z3, z4, pow_zero, Nat.div_one, zero_add, add_zero, one_mul, mul_one, ← e6, ← e3, ← e2, ← e1, ← e7, e5,
      Nat.mul_add_div h, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Yard.tiles, ← e4, show C.H.P.W = _ from W, add_assoc]
    split_ifs with q; swap; · simp
    rw [q, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, one_mul]
    exact congrArg₂ (fun a b => _ * u [a, b]) (by ring) (by ring)
theorem untied_val {z l} (low : ∀ d ∈ ds, ∀ v ∈ d.vars, v.name < 2 ^ 50) (h : untied ds s z = some l) : ∃ y, Ok y ∧ ds.map (Aff.val y) = ds.map (Aff.val e) ∧
    l.map (Aff.val y) = ds.map (Aff.val e) ∧ ∀ f : Env → _, sumOver s.bound (fun y => prodF σ 0 s.ties y * f y) e = if ∀ q ∈ z, q.1.val (ds.map (Aff.val e)) = q.2 then f y else 0 := by
  unfold untied at h; split at h <;> split at h <;> try cases h
  · rename_i b t; obtain ⟨k, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    refine ⟨e, he, rfl, rfl, fun f => ?_⟩; obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := k <;> simp [b, t, ← is_val he k, eq_comm]
  · rename_i t; obtain ⟨k, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; exact ⟨e, he, rfl, rfl, by simp [t, k]⟩
  rename_i v _ t; obtain ⟨⟨rfl, lt, n, up⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨up, nd⟩ := rising_ok up
  replace nd : s.bound.Nodup := nd.imp fun h e => h.ne (congrArg _ e)
  have out {w : Var} (k : w.name < 2 ^ 50) : w ∉ s.bound := fun m => k.not_ge (up w m).1
  obtain ⟨y, hy, is, off⟩ := exists_radix (List.nodup_reverse.2 nd) _ ((he v).trans_lt lt) e he; simp only [List.mem_reverse] at off
  have same : ds.map (Aff.val y) = ds.map (Aff.val e) := List.map_congr_left fun d m => d.congr fun w k => off w (out (low d m w k))
  rw [← off v (out n)] at is
  refine ⟨y, hy, same, by simp only [← same, List.map_map, comp_def, Aff.val_sub, val_update_var, is, update_eq_self], fun f => ?_⟩
  have tie (x) : prodF σ 0 s.ties x = if x v = (radix s.bound.reverse).val x then 1 else 0 := by simp [t, show Aff.val x ⟨0, [(1, v)]⟩ = x v from val_var ..]
  rw [Even.sumOver_off _ (e' := y) fun v n => (off v n).symm, sumOver_single nd hy fun x hx k ⟨w, m, ne⟩ => ?_, tie, if_pos is.symm, one_mul, if_pos nofun]
  rw [tie, if_neg fun q => ne (radix_inj hx hy (by rw [← q, k v (out n), is]) w (List.mem_reverse.2 m)), zero_mul]
variable {filed more} (h : Filed p C S filed more) (r : S.Runs u)
include h r
theorem under_val (c : C.under ms a) : (u [a.val e, C.row] = 1 ∨ u [a.val e, C.row] = 0) ∧ ((∀ m ∈ ms, u [m.val e, C.row] = 1) → u [a.val e, C.row] = 1) := by
  simp only [Site.under, Site.find, Option.any_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq, List.isSublist_iff_sublist, Option.filter_eq_some_iff, Option.map_eq_some_iff, decide_eq_true_eq] at c
  obtain ⟨_, ⟨⟨g, f, rfl⟩, lo, hi⟩, m, k, le, top, sub⟩ := c; obtain ⟨n, run⟩ := r _ (h.marks g (Tree.last_mem f))
  have : a.val e ≤ m.val e := add_le_add le ((sub.map _).sum_le_sum fun _ _ => Nat.zero_le _)
  have := a.c_le e; have := m.val_le he
  have v x (i : g.1.c ≤ x) (j : x ≤ g.1.c + g.1.top) : u [x, C.row] = if x - g.1.c < n then 1 else 0 := by rw [← run _ (by dsimp only; omega), Nat.add_sub_cancel' i, h.sizes.1]
  rw [v _ (by omega) (by omega)]
  refine ⟨by split <;> simp, fun all => ?_⟩
  have := all m k; rw [v _ (by omega) (by omega)] at this
  split_ifs at * <;> first | rfl | assumption | omega
open scoped Classical in
theorem gates_val {fs own} (g : List.mapM C.gate fs = some own) (c : own.all (C.under ms) && ms.all (C.under own)) :
    prodF σ 0 fs e = if ∀ m ∈ ms, u [m.val e, C.row] = 1 then 1 else 0 := by
  simp only [Bool.and_eq_true, List.all_eq_true] at c
  rw [← if_congr (P := ∀ m ∈ own, u [m.val e, C.row] = 1) ⟨fun k m j => (under_val he h r (c.2 m j)).2 k, fun k m j => (under_val he h r (c.1 m j)).2 k⟩ rfl rfl]
  replace c m j := (under_val he h r (c.1 m j)).1
  induction fs generalizing own with
  | nil => cases g; simp
  | cons f fs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at g; obtain ⟨x, k, l, g, rfl⟩ := g
    unfold Site.gate at k; split at k; swap; · cases k
    obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; rw [List.forall_mem_cons, even_val he] at c
    rw [prodF_cons, ih g c.2]; obtain z | z := c.1 <;> simp [z, even_val he]
open scoped Classical in
theorem parts_val (low : ∀ d ∈ ds, ∀ v ∈ d.vars, v.name < 2 ^ 50) {xs} (g : List.mapM (Num.aff ds) xs = some ms) : ∀ {l l'}, C.parts ds (ms.map even) l l' → let is := ds.map (Aff.val e)
    sumT σ e (l.map fun s => C.H.term s.1 s.2) 0 = if ∀ m ∈ xs, u [m.val is, C.row] = 1 then
      (l'.map fun q : ℕ × _ × Where => if ∀ z ∈ q.2.1, z.1.val is = z.2 then (q.1 : ZMod p) * q.2.2.val C.row u is else 0).sum else 0
  | [], [], _ => by simp
  | s :: l, q :: l', c => by
    simp only [Site.parts, Site.part, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at c
    obtain ⟨⟨n, ⟨_, a, b⟩, _, t, c⟩, d⟩ := c; obtain ⟨y, hy, i, j, t⟩ := untied_val (u := u) he low t
    have : (ms.map even).map (Aff.val y) = xs.map (·.val (ds.map (Aff.val e))) := by
      clear * - g i hy; induction xs generalizing ms with
      | nil => cases g; rfl
      | cons x xs ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at g; obtain ⟨x, k, l, g, rfl⟩ := g
        simp only [List.map_cons, ih g, even_val hy, aff_val hy k, i]
    have := congrArg (∀ m ∈ ·, u [m, C.row] = 1) this; simp only [List.forall_mem_map (f := Aff.val y), List.forall_mem_map (l := xs)] at this
    simp only [List.map_cons, sumT_cons, parts_val low g d, lies_val h.sizes.2 c he, prodF_append, mul_assoc, t, j, gates_val hy h r a (Bool.and_eq_true_iff.2 b), this, n, List.sum_cons]
    split_ifs <;> simp
omit he
/-- **The published tensor reads what the sight says.** -/
theorem sees_holds {x} (c : C.sees x) (m : ∃ q ∈ filed, q.1.n = x.n) : x.Holds S.row u (Bridge.read (filed.map (·.1) ++ more) σ x.n) := fun is box => by
  simp only [Site.sees, Option.any_eq_true, decide_eq_true_eq] at c
  obtain ⟨y, look, ⟨key, size, up⟩, head, ms, g, l, body, c⟩ := c; generalize runsOf .. = runs at *
  obtain ⟨up, -, low⟩ := List.pairwise_append.1 (rising_ok up).2
  obtain ⟨e, he, rfl⟩ := exists_groups (gs := runs) (by rw [← size, List.forall₂_map_right_iff] at box; exact box.flip) (up.imp fun h e => h.ne (congrArg _ e))
  obtain ⟨q, m, n⟩ := m
  obtain ⟨_, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun z : Entry => z.n = x.n).2 ⟨_, List.mem_map_of_mem (f := (·.1)) m, decide_eq_true n⟩)
  obtain ⟨q, m, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some f); replace n := of_decide_eq_true (List.find?_some f :)
  have a := List.all_eq_true.1 h.all q m; rw [Site.filed, if_neg (n ▸ key)] at a
  obtain ⟨_, k, -, v⟩ := Site.alike_at (Site.sorted h.sorted) (h.hold r) (E := filed.map (·.1) ++ more) (of_decide_eq_true a).2 (by rw [List.find?_append, n, f]; rfl)
  rw [n] at k v; cases look.symm.trans k; simp only [ZMod.coe_valMinAbs] at v
  rw [← heads_val he head, v e he, ← h.sizes.1, ← parts_val he h r (List.forall_mem_map.2 fun g m v k => low v (List.mem_flatten.2 ⟨g, m, vars_radix g ▸ k⟩) _ (.head _)) g c,
    List.map_append, List.map_map]
  suffices y.body = l.map fun s => C.H.term s.1 s.2 by rw [← this]; rfl
  clear * - body; generalize y.body = ts at body; induction ts generalizing l with
  | nil => cases body; rfl
  | cons t ts ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at body; obtain ⟨x, k, l, g, rfl⟩ := body
    unfold spotOf at k; split at k; swap; · cases k
    rename_i z; obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
    rw [List.map_cons, ih _ g]; simp [Plan.term, Plan.tiled, ← List.reverse_cons, ← z]
end KL.Lots
