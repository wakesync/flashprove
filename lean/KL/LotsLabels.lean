-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsLabels.lean: live tiles and pages in a row, their labels, and the lines that these keep. -/
import KL.LotsMarks
import KL.LotsDigits
set_option linter.unusedSectionVars false
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
variable {p : ℕ} [Big p] (M : Marks) (W : World) (w v : List ℕ → ℤ) {e : Env}
local notation "σ" w => fun (_ : ℕ) l => ((w l : ℤ) : ZMod p)
theorem count_rows {α} (f : α → List ℕ) (y) : ∀ (l : List α) n, (l.mapIdx fun n x => (f x).map (n, ·)).flatten.count (n, y) = l[n]?.elim 0 fun x => (f x).count y
  | [], _ => rfl
  | a :: l, n => by
    have s : (l.mapIdx fun n x => (f x).map (n + 1, ·)).flatten = (l.mapIdx fun n x => (f x).map (n, ·)).flatten.map (Prod.map (· + 1) id) := by simp [List.map_flatten, List.mapIdx_eq_zipIdx_map, comp_def]
    rw [List.mapIdx_cons, List.flatten_cons, List.count_append, s]; cases n with
    | zero => rw [List.count_map_of_injective _ _ (Prod.mk_right_injective 0), List.count_eq_zero_of_not_mem (a := (0, y)) (by simp)]; rfl
    | succ n => rw [List.count_eq_zero_of_not_mem (by simp), zero_add, List.getElem?_cons_succ, ← count_rows f y l n]; exact List.count_map_of_injective _ _ ((add_left_injective 1).prodMap injective_id) (n, y)
namespace Region
variable (R : Region) (L : ℕ)
/-- The tensor and the number of each tile in use. -/
def list : List (ℕ × ℕ) := (R.shapes.mapIdx fun n x => (x.piece.numbers M W).map (n, ·)).flatten
def hotValue (x : ℕ) : ℤ := if (R.list M W)[x % R.tiles]?.map (·.1) = some (x / R.tiles) then 1 else 0
def numberValue (x : ℕ) : ℤ := if (R.list M W)[x % R.tiles]?.any fun q => R.shapes[q.1]?.any (x / R.tiles / 2 < ·.bits) ∧ q.2 / 2 ^ (x / R.tiles / 2) % 2 ≠ x / R.tiles % 2 then 0 else 1
def Labelled : Prop := (∀ x < R.tiles * R.shapes.length, w [R.hot + x, M.row] = R.hotValue M W x) ∧ ∀ x < R.tiles * (2 * R.bits), w [R.number + x, M.row] = R.numberValue M W x
def gathered (tile col : ℕ) : ℤ := (R.list M W)[tile]?.elim 0 fun q => R.shapes[q.1]?.elim 0 fun x => v [col, x.base + q.2]
/-- Each tile is a copy of its tensor's row in v. -/
def Gathers : Prop := ∀ r < R.rows, ∀ h < R.high, ∀ card < 8, ∀ i < R.span, w [L * card + i + R.span * h, R.dealt (R.first + r)] = R.gathered M W v (R.high * r + h) (L * card + i)
/-- The value at a place of the region. -/
def value (l : List ℕ) : ℤ := let c := l.getD 0 0; let r := l.getD 1 0 - R.tree; R.gathered M W v (R.high * (R.each * (r % 8) + r / 8 - R.first) + c % L / R.span) (L * (c / L) + c % L % R.span)
variable {M W w v R L}
theorem gathers (c : R.fits M L) (put : ∀ r < R.rows, ∀ card < 8, ∀ i < L, w [L * card + i, R.dealt (R.first + r)] = R.value M W v L [L * card + i, R.dealt (R.first + r)]) : R.Gathers M W w v L := fun r hr h hh k hk i hi => by
  obtain ⟨⟨-, -, s, l, f, -⟩, -⟩ := of_decide_eq_true c
  have u : i + R.span * h < L := by have := Nat.mul_le_mul_left R.span (Nat.succ_le_of_lt hh); rw [Nat.mul_succ] at this; omega
  have := Nat.div_lt_of_lt_mul (show R.first + r < R.each * 8 by omega); have z := Nat.div_add_mod (R.first + r) R.each; have := Nat.zero_le ((R.first + r) / R.each)
  rw [add_assoc, put r hr k hk _ u]
  simp only [value, List.getD_cons_zero, List.getD_cons_succ, Nat.mul_add_mod, Nat.mod_eq_of_lt u, Nat.mul_add_div (Nat.zero_lt_of_lt u), Nat.div_eq_of_lt u, Nat.add_mul_div_left _ _ s, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, add_zero, zero_add,
    show (R.dealt (R.first + r) - R.tree) % 8 = (R.first + r) / R.each by unfold dealt; omega, show (R.dealt (R.first + r) - R.tree) / 8 = (R.first + r) % R.each by unfold dealt; omega, z, Nat.add_sub_cancel_left]
theorem of_list (c : R.fits M L) {t : ℕ} {q} (h : (R.list M W)[t]? = some q) : ∃ x, R.shapes[q.1]? = some x ∧ q.2 < 2 ^ x.bits := by
  have := List.count_pos_iff.2 (List.mem_of_getElem? h); rw [list, count_rows] at this
  cases k : R.shapes[q.1]? <;> rw [k] at this; · cases this
  exact ⟨_, rfl, Piece.numbers_lt (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true c).2 _ (List.mem_of_getElem? k))).2.2 _ (List.count_pos_iff.1 this)⟩
theorem sum_tiles (met : (R.demand M).Met W) {n x} (m : R.shapes[n]? = some x) (y) : ∑ t ∈ range R.tiles, (if (R.list M W)[t]? = some (n, y) then 1 else 0 : ZMod p) = (x.piece.numbers M W).count y := by
  rw [sum_count _ (T := R.tiles) (le_of_eq_of_le ?_ met), list, count_rows, m]; rfl
  rw [list, List.length_flatten]; exact congrArg _ (List.ext_getElem (by simp [demand]) (by simp [demand, Piece.length_numbers]))
theorem tile_lt (c : R.fits M L) (he : Ok e) : R.tile.val e = R.high * e R.row + e R.along ∧ R.tile.val e < R.tiles ∧ e R.row < R.rows ∧ e R.along < R.high := by
  obtain ⟨⟨a, b, -⟩, -⟩ := of_decide_eq_true c
  have r : e R.row < R.rows := Nat.lt_of_le_pred a (he _); have h : e R.along < R.high := Nat.lt_of_le_pred b (he _); have := Nat.mul_le_mul_left R.high (Nat.succ_le_of_lt r)
  simp only [tile, Aff.val, tiles, mul_comm R.rows, Nat.mul_succ] at this ⊢; simp; omega
theorem entry_val (c : R.fits M L) (g : R.Gathers M W w v L) {a b : Aff} (k : a.most < 8 ∧ b.most < R.span) (low : ∀ u ∈ R.deal, u ∉ a.vars ∧ u ∉ b.vars) (he : Ok e) :
    sumOver R.deal (prodF (σ w) 0 (R.entry L a b)) e = R.gathered M W v (R.tile.val e) (L * a.val e + b.val e) := by
  obtain ⟨t, -, r, h⟩ := tile_lt c he; obtain ⟨⟨-, -, -, -, f, -⟩, -⟩ := of_decide_eq_true c
  simp only [deal, List.forall_mem_cons] at low
  rw [t, ← g _ r _ h _ ((a.val_le he).trans_lt k.1) _ ((b.val_le he).trans_lt k.2)]
  have s (i j) (hj : j < R.each) : prodF (σ w) 0 (R.entry L a b) (update (update e (fresh 7 3) i) (fresh (R.each - 1) 4) j) =
      if R.first + e R.row = R.each * i + j then (w [L * a.val e + b.val e + R.span * e R.along, R.dealt (R.first + e R.row)] : ZMod p) else 0 := by
    simp only [entry, prodF_cons, prodF_nil, List.map_cons, List.map_nil, Head.val_tie, Head.val_leaf, Aff.val_add, Aff.val_scale, Aff.val_update _ low.1.1, Aff.val_update _ low.1.2, Aff.val_update _ low.2.1.1, Aff.val_update _ low.2.1.2, val_shift]
    simp [Aff.val, row, along, fresh, update_apply]
    refine if_ctx_congr .rfl (fun u => ?_) fun _ => rfl
    rw [u, dealt, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, add_zero, add_assoc R.tree]
  simp only [deal, sumOver_cons, sumOver_nil, show (fresh (R.each - 1) 4).top + 1 = R.each from Nat.sub_add_cancel (by omega)]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j m => s i j (mem_range.1 m), ← sum_range_mul (fun y => if R.first + e R.row = y then _ else 0), sum_ite_eq, if_pos (mem_range.2 (by show _ < 8 * _; omega))]
section
variable (put : R.Labelled M W w) {t : Aff} (ht : t.val e < R.tiles)
include put ht
theorem hot_val {n : Aff} (hn : n.val e < R.shapes.length) : (R.hotAt M n t).1.val (σ w) 0 ((R.hotAt M n t).2.map (Aff.val e)) = if (R.list M W)[t.val e]?.map (·.1) = some (n.val e) then 1 else 0 := by
  have := Nat.mul_le_mul_left R.tiles (Nat.succ_le_of_lt hn); rw [Nat.mul_succ] at this
  simp only [hotAt, Marks.word, Head.val_leaf, List.map_cons, List.map_nil, Aff.val_add, Aff.val_scale, val_num, add_assoc]
  rw [put.1 _ (by omega), hotValue, Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]; simp
theorem number_val {k d : Aff} (hk : k.val e < R.bits) (hd : d.val e ≤ 1) : (R.numberAt M k d t).1.val (σ w) 0 ((R.numberAt M k d t).2.map (Aff.val e)) =
    if (R.list M W)[t.val e]?.any fun q => R.shapes[q.1]?.any (k.val e < ·.bits) ∧ q.2 / 2 ^ k.val e % 2 ≠ d.val e then 0 else 1 := by
  have := Nat.mul_le_mul_left R.tiles (show (2 * k.val e + d.val e).succ ≤ 2 * R.bits by omega); rw [Nat.mul_succ] at this
  simp only [numberAt, Marks.word, Head.val_leaf, List.map_cons, List.map_nil, Aff.val_add, Aff.val_scale, val_num, add_assoc]
  rw [put.2 _ (by omega), numberValue, Nat.mul_add_mod, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, add_zero, show (2 * k.val e + d.val e) / 2 = k.val e by omega, show (2 * k.val e + d.val e) % 2 = d.val e by omega]; simp
theorem label_val (c : R.fits M L) {n x} {ds : List Aff} (m : R.shapes[n]? = some x) (l : ds.length = x.bits) (b : ∀ d ∈ ds, d.val e ≤ 1) :
    prodF (σ w) 0 (R.label M n ds t) e = if (R.list M W)[t.val e]? = some (n, (spelled ds).val e) then 1 else 0 := by
  rw [label, prodF_cons, hot_val (n := num _) put ht (List.getElem?_eq_some_iff.1 m).1, val_num]
  obtain h | ⟨⟨k, y⟩, h⟩ := (R.list M W)[t.val e]?.eq_none_or_eq_some; · simp [h]
  by_cases u : k = n; swap; · simp [h, u]
  obtain ⟨x', m', s⟩ := of_list c h; subst u; obtain rfl := Option.some.inj (m.symm.trans m')
  have := (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true c).2 _ (List.mem_of_getElem? m))).2.1
  rw [prod_digits b (l ▸ s) fun j u d i => by rw [number_val put ht (by rw [val_num]; omega) (b d i)]; simp [h, m, ← l, u]]; simp [h]
end
theorem read_ok (c : R.fits M L) (met : (R.demand M).Met W) (put : R.Labelled M W w) (g : R.Gathers M W w v L) {n x a b} {ds : List Aff} (m : R.shapes[n]? = some x) (k : a.most < 8 ∧ b.most < R.span ∧ ds.length = x.bits ∧ ∀ d ∈ ds, d.most ≤ 1)
    (low : ∀ y ∈ a :: b :: ds, ∀ u ∈ y.vars, u.name < 2 ^ 55) (he : Ok e) : sumOver (R.row :: R.along :: R.deal) (prodF (σ w) 0 (R.label M n ds R.tile ++ R.entry L a b)) e =
      (x.piece.numbers M W).count ((spelled ds).val e) * v [L * a.val e + b.val e, x.base + (spelled ds).val e] := by
  have far {y} (i : y ∈ [a, b, spelled ds]) (u) (j : u ∈ R.row :: R.along :: R.deal) : u ∉ y.vars := fun z => by
    have : u.name < 2 ^ 55 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at i
      rcases i with rfl | rfl | rfl; exacts [low _ (.head _) u z, low _ (.tail _ (.head _)) u z, let ⟨d, i, z⟩ := vars_spelled z; low d (.tail _ (.tail _ i)) u z]
    simp only [deal, List.mem_cons, List.not_mem_nil, or_false] at j; rcases j with rfl | rfl | rfl | rfl <;> exact absurd this (Nat.not_lt.2 (Nat.le_add_right ..))
  have same {y} (i : y ∈ [a, b, spelled ds]) {s z z'} (o : s ⊆ R.row :: R.along :: R.deal) (h : ∀ u ∉ s, z u = z' u) : y.val z = y.val z' := Aff.congr y fun u j => h u fun q => far i u (o q) j
  obtain ⟨⟨r, h, -⟩, -⟩ := of_decide_eq_true c
  rw [← sum_tiles met m, sum_mul, tiles, sum_range_mul, show _ :: _ :: R.deal = [_, _] ++ R.deal from rfl, sumOver_append, sumOver_congr (g := fun z => (if (R.list M W)[R.high * z R.row + z R.along]? = some (n, (spelled ds).val e) then 1 else 0) *
    (v [L * a.val e + b.val e, x.base + (spelled ds).val e] : ZMod p)) _ he fun z hz u => ?_]
  · simp [sumOver_cons, row, along, fresh, Nat.sub_add_cancel r, Nat.sub_add_cancel h]
  rw [sumOver_congr (g := fun y => (if (R.list M W)[R.tile.val z]? = some (n, (spelled ds).val e) then 1 else 0) * prodF (σ w) 0 (R.entry L a b) y) _ hz fun y hy u' => ?_, sumOver_mul,
    entry_val c g ⟨k.1, k.2.1⟩ (fun u j => ⟨far (by simp) u (by simp [j]), far (by simp) u (by simp [j])⟩) hz, same (y := a) (by simp) (by simp) u, same (y := b) (by simp) (by simp) u, (tile_lt c hz).1]
  · split_ifs with q <;> simp [gathered, *]
  rw [prodF_append, label_val put (tile_lt c hy).2.1 c m k.2.2.1 fun d i => (d.val_le hy).trans (k.2.2.2 d i), same (y := spelled ds) (by simp) (by simp) u', same (y := spelled ds) (by simp) (by simp) u,
    (tile_lt c hy).1, (tile_lt c hz).1, u' _ (by simp [deal, row, fresh]), u' _ (by simp [deal, along, fresh])]
theorem marked_ok (c : R.fits M L) (put : R.Labelled M W w) (g : R.Gathers M W w v L) (small : ∀ q ∈ R.ranges, (q.1.Nodup ∧ q.2.1 ≤ 0 ∧ 0 ≤ q.2.2) ∧ ∀ n ∈ q.1, ∃ x ∈ R.shapes[n]?,
    ∀ card < 8, ∀ i < R.span, ∀ y < 2 ^ x.bits, q.2.1 ≤ v [L * card + i, x.base + y] ∧ v [L * card + i, x.base + y] ≤ q.2.2) : ∀ q ∈ R.marked M L, Keeps w p q := List.forall_mem_map.2 fun q m e ⟨he, _⟩ => by
  obtain ⟨⟨n, lo, hi⟩, s⟩ := small q m; have sp : R.span - 1 < R.span := Nat.sub_one_lt (of_decide_eq_true c).1.2.2.1.ne'
  have term (k) (i : k ∈ q.1) : Term.val (σ w) 0 e ⟨1, R.deal, R.hotAt M (num k) R.tile :: R.entry L (var (fresh 7 5)) (var (fresh (R.span - 1) 6))⟩ =
      (if (R.list M W)[R.tile.val e]?.map (·.1) = some k then 1 else 0) * R.gathered M W v (R.tile.val e) (L * e (fresh 7 5) + e (fresh (R.span - 1) 6)) := by
    obtain ⟨x, j, -⟩ := s k i
    rw [Term.val, Int.cast_one, one_mul, ← val_var e (fresh 7 5), ← val_var e (fresh _ 6), ← entry_val c g ⟨by simp [fresh], by simpa [fresh] using sp⟩ (by simp [deal, fresh]) he, ← sumOver_mul]
    exact sumOver_congr _ he fun y hy u => by rw [prodF_cons, hot_val (n := num _) put (tile_lt c hy).2.1 (List.getElem?_eq_some_iff.1 j).1, (tile_lt c hy).1, (tile_lt c he).1, u _ (by simp [deal, row, fresh]), u _ (by simp [deal, along, fresh])]; rfl
  simp only [sumT, List.map_map, comp_def, List.map_congr_left term, ← List.sum_toFinset _ n]
  obtain h | ⟨⟨k, y⟩, h⟩ := (R.list M W)[R.tile.val e]?.eq_none_or_eq_some; · exact ⟨0, lo, hi, by simp [h]⟩
  by_cases i : k ∈ q.1; swap; · exact ⟨0, lo, hi, by simp [h, i]⟩
  obtain ⟨x, j, b⟩ := s k i; obtain ⟨_, j', l⟩ := of_list c h; obtain rfl := Option.some.inj (j.symm.trans j')
  have := b _ (Nat.lt_succ_of_le (he (fresh 7 5))) _ ((he (fresh _ 6)).trans_lt sp) y l
  exact ⟨_, this.1, this.2, by simp [h, i, gathered, j']⟩
theorem lines_ok (h : M.Seat W w) (c : R.fits M L) (met : (R.demand M).Met W) (put : R.Labelled M W w) : ∀ q ∈ R.lines M, Keeps w p q := by
  obtain ⟨⟨r, a, -, -, -, n, -⟩, s⟩ := of_decide_eq_true c; simp only [List.all_eq_true, decide_eq_true_eq] at s
  have T : R.tiles - 1 < R.tiles := Nat.sub_one_lt (Nat.mul_pos r a).ne'; have len := List.length_pos_iff.2 n
  have t {e} (he : Ok e) : (var (fresh (R.tiles - 1) 1)).val e < R.tiles := (val_var ..).trans_lt ((he _).trans_lt T)
  have hot {e} (he : Ok e) (j) := hot_val (p := p) put (t he) (n := var (fresh (R.shapes.length - 1) j)) ((val_var ..).trans_lt (Nat.lt_of_le_pred len (he _)))
  refine List.forall_mem_cons.2 ⟨keeps_zero fun e he => ?_, List.forall_mem_cons.2 ⟨keeps_zero fun e he => ?_, fun q m => ?_⟩⟩
  · simp only [sumT_cons, Term.val, prodF_cons_fun]
    rw [sumOver_congr _ he fun y hy _ => by rw [hot hy, hot hy], sumOver_congr [_] he fun y hy _ => by rw [hot hy]]
    simp only [sumOver_cons, sumOver_nil, val_var, update_apply, fresh, Var.mk.injEq, add_right_inj, Nat.reduceEqDiff, and_false, if_false, if_true]
    cases Option.map _ _ <;> simp; split_ifs <;> simp
  · have k : e (fresh (R.bits - 1) 0) < R.bits := Nat.lt_of_le_pred (let ⟨_, m⟩ := List.exists_mem_of_ne_nil _ n; (s _ m).1.trans_le (s _ m).2.1) (he _)
    rw [sumT_cons, sumT_cons, sum_pick (fun x => if e (fresh (R.bits - 1) 0) < x.bits then 1 else 0) ((R.list M W)[e (fresh (R.tiles - 1) 1)]?.elim R.shapes.length (·.1)) fun n x m => ?_, Term.val,
      sumOver_congr _ he fun y hy u => by rw [prodF_cons, number_val put (t hy) (by rw [val_var, u _ (by simp [fresh])]; exact k) ((val_var ..).trans_le (hy _)), val_var, val_var, val_var, u _ (by simp [fresh]), u (fresh _ 1) (by simp [fresh])]]
    · simp only [sumOver_cons, sumOver_nil, update_self, show (fresh 1 2).top = 1 from rfl, sum_range_succ]
      obtain o | ⟨⟨j, y⟩, o⟩ := (R.list M W)[e (fresh (R.tiles - 1) 1)]?.eq_none_or_eq_some; · simp [o, Term.val]; ring
      obtain ⟨x, m, -⟩ := of_list c o
      by_cases u : e (fresh (R.bits - 1) 0) < x.bits <;> rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ e (fresh (R.bits - 1) 0)) with z | z <;> simp [o, Term.val, show R.shapes[j]? = _ from m, u, z] <;> ring
    have l := (List.getElem?_eq_some_iff.1 m).1
    rw [Term.val, sumOver_congr _ he fun y hy u => by rw [prodF_cons, prodF_cons, hot_val (n := num _) put (t hy) l, val_var, u _ (by simp [fresh]), List.map_cons, val_var, u _ (by simp [fresh])]]
    simp only [sumOver_cons, sumOver_nil, show (fresh (x.bits - 1) 3).top + 1 = x.bits from Nat.sub_add_cancel (s x (List.mem_of_getElem? m)).1]
    cases (R.list M W)[e (fresh (R.tiles - 1) 1)]? <;> simp [l.ne']
  obtain ⟨_, m', i⟩ := List.mem_flatten.1 m; obtain ⟨j, l, rfl⟩ := List.mem_mapIdx.1 m'; clear m m'; have m := List.getElem?_eq_getElem l
  generalize R.shapes[j] = x at m i; have b := s x (List.mem_of_getElem? m)
  obtain rfl | i := List.mem_cons.1 i
  · refine keeps_zero fun e he => ?_
    have y : e (fresh (2 ^ x.bits - 1) 0) < 2 ^ x.bits := Nat.lt_of_le_pred (by positivity) (he _)
    simp only [sumT_cons, Term.val, Piece.live_sum h b.2.2 (y := var (fresh (2 ^ x.bits - 1) 0)) (by simp [fresh]) he, ← sum_tiles met m, sumOver_cons, show (fresh (R.tiles - 1) 1).top + 1 = R.tiles from Nat.sub_add_cancel (Nat.zero_lt_of_lt T)]
    rw [sum_congr rfl fun k i => (sumOver_congr _ (he.update (Nat.le_pred_of_lt (mem_range.1 i))) fun z hz u => ?_).trans (sum_bits (if (R.list M W)[k]? = some (j, e (fresh (2 ^ x.bits - 1) 0)) then 1 else 0) y)]; · simp
    have o {a} (k) (l : k < 9) : fresh a k ∉ bitsOf x.bits := fun m => by have := mem_bitsOf m; simp only [fresh] at this; omega
    rw [prodF_cons, label_val put (t hz) c m (by simp) (List.forall_mem_map.2 fun v m => (val_var ..).trans_le ((mem_bitsOf m).1 ▸ hz v)), val_var, u _ (o 1 (by omega)), update_self, List.map_cons, val_var, u _ (o 0 (by omega)), update_of_ne (by simp [fresh])]
    split_ifs <;> simp_all
  obtain ⟨u, i⟩ := List.mem_ite_nil_right.1 i; obtain rfl := List.mem_singleton.1 i
  refine keeps_zero fun e he => ?_
  have k : e (fresh (R.bits - x.bits - 1) 0) ≤ R.bits - x.bits - 1 := he _
  simp only [sumT_cons, Term.val, one, sumOver_nil, prodF_cons]
  rw [hot_val (n := num _) put (t he) l, number_val put (t he) (by rw [val_shift]; omega) ((val_var ..).trans_le (he _))]
  obtain _ | ⟨a, y⟩ := (R.list M W)[(var (fresh (R.tiles - 1) 1)).val e]?; · simp
  by_cases z : a = j <;> simp [z, m]
end Region
end KL.Lots
