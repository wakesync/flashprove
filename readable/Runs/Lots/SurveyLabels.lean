-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.SurveyLive
/- The lines on labels of tiles and pages, in numbers. -/
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
def both {α β} (f : α → β → Bool) : List α → List β → Bool := List.all₂ f
def Site.yard (C : Site) (Y : Yard) (R : Region) : Bool :=
  decide ([R.tree, R.each, R.first, R.rows, R.span, R.high, R.hot, R.number, R.bits] =
    [Y.tree, Y.each, Y.first, Y.rows, 512 * 2 ^ Y.tile, Y.high, Y.hot, Y.number, Y.bits] ∧
    (0 < Y.rows ∧ 0 < Y.high ∧ 0 < Y.bits ∧ Y.first + Y.rows ≤ 8 * Y.each) ∧ 0 < Y.shapes.length ∧ Y.shapes.length ≤ 4096) &&
  both (fun x z => decide (x.1 = z.bits ∧ 0 < x.1) && C.lives x.2.1 z.piece) Y.shapes R.shapes &&
  (R.ranges.all (fun q => decide (q.1.Nodup ∧ q.2.1 ≤ 0 ∧ 0 ≤ q.2.2) && q.1.all fun n => Y.shapes[n]?.any (·.2.2 = some q.2)) &&
    Y.shapes.zipIdx.all fun x => x.1.2.2.all fun r => R.ranges.any fun q => q.2 = r ∧ x.2 ∈ q.1)
def Site.book (C : Site) (G : Book) (P : Pages) : Bool :=
  decide ([P.words, P.count, P.bits, P.blank] = [G.words, G.count, G.bits, G.blank] ∧ 0 < G.count ∧ 0 < G.bits) &&
  both C.lives (G.members.insertionSort (·.base ≤ ·.base)) (P.pieces.insertionSort (·.base ≤ ·.base))
def Yard.rules (Y : Yard) : List Rule :=
  .bits Y.number (Y.tiles * (2 * Y.bits)) :: if Y.shapes.length = 1 then [] else [.bits Y.hot (Y.tiles * Y.shapes.length)]

variable {p : ℕ} [Big p] {C : Site} {u : List ℕ → ZMod p} {e : Env} {M : Marks}
local notation "σ" => fun _ : ℕ => u
theorem both_iff {α β} {f : α → β → Bool} : ∀ {l m}, both f l m → List.Forall₂ (f · ·) l m := (List.all₂_eq_true ..).1
theorem tidy_zero {ts l} : Bridge.Tidy (zero ts :: l) u ↔ (∀ e, Ok e → sumT σ e ts 0 = 0) ∧ Bridge.Tidy l u := List.forall_mem_cons.trans <| and_congr_left' <|
  forall₂_congr fun _ _ => ⟨fun ⟨n, a, b, c⟩ => by rw [show sumT σ _ ts 0 = _ from c, le_antisymm b a]; exact Int.cast_zero, fun h => ⟨0, le_rfl, le_rfl, h.trans Int.cast_zero.symm⟩⟩
theorem tidy_nil : Bridge.Tidy [] u ↔ True := iff_true_intro nofun
theorem tidy_each {α} {l : List α} {f} : Bridge.Tidy (l.mapIdx f).flatten u ↔ ∀ n x, l[n]? = some x → Bridge.Tidy (f n x) u := List.forall_mem_flatten.trans
  ⟨fun h n _ m => let ⟨l, e⟩ := List.getElem?_eq_some_iff.1 m; e ▸ h _ (List.mem_mapIdx.2 ⟨n, l, rfl⟩),
    fun h _ a => let ⟨n, l, e⟩ := List.mem_mapIdx.1 a; e ▸ h n _ (List.getElem?_eq_getElem l)⟩
theorem fresh_lt {n j} (he : Ok e) (h : 0 < n) : e (fresh (n - 1) j) < n := Nat.lt_of_le_pred h (he _)
theorem ranging {n j} (h : 0 < n) {P : Env → Prop} : (∀ e, Ok e → P e) ↔ ∀ i < n, ∀ e, Ok e → P (update e (fresh (n - 1) j) i) :=
  ⟨fun a _ l _ he => a _ (he.update (Nat.le_pred_of_lt l)), fun a e he => update_eq_self _ e ▸ a _ (fresh_lt he h) e he⟩
theorem none_left {P : Prop} : (∀ e, Ok e → P) ↔ P := ⟨(· _ ok_zero), fun a _ _ => a⟩
theorem numbered {n} {Q : Env → Prop} {P : ℕ → Prop} (h : ∀ e, Ok e → (Q e ↔ P (e (fresh (2 ^ n - 1) 0)))) : (∀ e, Ok e → Q e) ↔ ∀ y < 2 ^ n, P y := by
  rw [forall₂_congr h, ranging (j := 0) (Nat.two_pow_pos n)]; simp only [update_self, none_left]
theorem prod_spelled (D : ℕ → ℕ → ZMod p) : ∀ {vs : List Var} {f : ℕ → Var → Factor}, (∀ v ∈ vs, e v ≤ 1) →
    (∀ k v, (f k v).1.val σ 0 ((f k v).2.map (Aff.val e)) = D k (e v)) →
    prodF σ 0 (vs.mapIdx f) e = ∏ b ∈ range vs.length, D b ((spelled (vs.map var)).val e / 2 ^ b % 2)
  | [], _, _, _ => rfl
  | v :: vs, _, h, g => by
    have := h v (.head _)
    rw [List.mapIdx_cons, prodF_cons, g, prod_spelled (fun b => D (b + 1)) (fun x m => h x (.tail _ m)) fun k => g (k + 1), List.length_cons, prod_range_succ',
      mul_comm, List.map_cons, spelled_cons, val_var]
    congr 2; swap; · omega
    funext b; rw [pow_succ', ← Nat.div_div_eq_div_mul]; congr 3; omega
/-- The sum over tiles or pages of the product that tests a label. -/
theorem sum_labels {n bits fs} {f : ℕ → Var → Factor} (c : ℕ → ZMod p) (D : ℕ → ℕ → ℕ → ZMod p) (pos : 0 < n) (he : Ok e) :
    let t := fresh (n - 1) 1; let y := fresh (2 ^ bits - 1) 0; (∀ x, prodF σ 0 fs x = c (x t)) →
    (∀ x k v, (f k v).1.val σ 0 ((f k v).2.map (Aff.val x)) = D (x t) k (x v)) →
    Term.val σ 0 e ⟨1, t :: bitsOf bits, (.tie 0, [var y, spelled ((bitsOf bits).map var)]) :: (fs ++ (bitsOf bits).mapIdx f)⟩ =
      ∑ i ∈ range n, c i * ∏ b ∈ range bits, D i b (e y / 2 ^ b % 2) := fun a d => by
  rw [Term.val, Int.cast_one, one_mul, sumOver_cons, show (fresh (n - 1) 1).top + 1 = n from Nat.sub_add_cancel pos]
  refine sum_congr rfl fun i m => (sumOver_congr _ (he.update (Nat.le_pred_of_lt (mem_range.1 m))) fun z hz k => ?_).trans (sum_bits _ (fresh_lt (j := 0) he (by positivity)))
  have o {a} (k) (l : k < 9) : fresh a k ∉ bitsOf bits := fun m => by have := mem_bitsOf m; simp only [fresh] at this; omega
  rw [prodF_cons, prodF_append, a, prod_spelled _ (fun v m => (mem_bitsOf m).1 ▸ hz v) (d z), k _ (o 1 (by omega)), update_self, List.map_cons, val_var,
    k _ (o 0 (by omega)), update_of_ne (by simp [fresh]), length_bitsOf]
  split_ifs with h <;> simp [h]
section
variable (r : C.Running (u [·, M.row])) {x s} (c : C.lives x s) {k : ℤ} {n : ℕ}
include r c
theorem live_val : Term.val σ 0 e ⟨k, s.vars, s.live M (var (fresh n 0))⟩ = k * x.sum M.row u (if e (fresh n 0) = · then 1 else 0) := by
  rw [Term.val, ← lives_sum (e := e) r c]; refine congrArg _ (sumOver_ext _ _ fun z a => ?_)
  simp [Piece.live, a (fresh n 0) fun m => by simpa [fresh] using Piece.vars_high _ m]
theorem blank_val {b} : Term.val σ 0 e ⟨1, s.vars, (.tie 0, [var (fresh n 0), num b]) :: s.masks M⟩ = if e (fresh n 0) = b then x.sum M.row u 1 else 0 := by
  rw [Term.val, ← lives_sum (e := e) r c, ← boole_mul, Int.cast_one, one_mul, ← sumOver_mul]; refine sumOver_ext _ _ fun z a => ?_
  simp [a (fresh n 0) fun m => by simpa [fresh] using Piece.vars_high _ m]
end
theorem book_iff {G P} (r : C.Running (u [·, C.row])) (c : C.book G P) : Bridge.Tidy (P.lines C.M) u ↔ G.Holds C.row u := by
  obtain ⟨words, count, bits, blank, pieces⟩ := P
  simp only [Site.book, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true] at c; obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, a, b⟩, c⟩ := c
  rw [Pages.lines, tidy_zero, tidy_zero, tidy_nil, and_true, ranging (j := 0) (Nat.mul_pos a b)]
  refine .trans (and_congr (forall₂_congr fun i _ => ?_) ?_) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  · simp [Term.val, one, Marks.word, Aff.val, num, Site.M, none_left, ← add_assoc, add_neg_eq_zero, add_right_comm G.words 1]
  refine numbered fun e he => ?_
  rw [sumT_cons, sumT_cons]
  erw [sum_labels (fs := []) 1 (fun t k d => u [G.words + (2 * (G.bits * t + k) + d), C.row]) a he (fun _ => rfl) fun x k v => by
    simp only [Marks.word, Head.val_leaf, List.map_cons, val_num, Site.M]; congr 2; simp [Aff.val]; ring,
    ← sumT_perm ((List.perm_insertionSort (·.base ≤ ·.base) pieces).flatMap_right _)]
  simp only [← ((List.perm_insertionSort (·.base ≤ ·.base) G.members).map _).sum_eq, Pi.one_apply, one_mul]
  replace c := both_iff c; generalize G.members.insertionSort (·.base ≤ ·.base) = l, pieces.insertionSort (·.base ≤ ·.base) = m at c
  rw [show sumT σ e (m.flatMap _) 0 = (if e (fresh (2 ^ G.bits - 1) 0) = G.blank then (l.map (·.sum C.row u 1)).sum else 0) -
    (l.map (·.sum C.row u (if e (fresh (2 ^ G.bits - 1) 0) = · then 1 else 0))).sum by
    induction c with
    | nil => simp
    | cons k _ ih => simp only [List.flatMap_cons, sumT_append, ih, sumT_cons, live_val (M := C.M) r k, blank_val (M := C.M) r k]; split_ifs <;> simp [Site.M] <;> ring]
  simp only [Term.val, one]; split_ifs with h <;> simp [h] <;> constructor <;> intro h <;> linear_combination h
/-- Bits whose total is a bit: only one is 1. -/
theorem only_one {n} {f : ℕ → ZMod p} (le : n ≤ 4096) (h : ∀ i < n, IsIdempotentElem (f i)) (s : IsIdempotentElem (∑ i ∈ range n, f i)) {i j}
    (a : i < n) (b : j < n) (ne : j ≠ i) (one : f i = 1) : f j = 0 := by
  classical
  refine ((IsIdempotentElem.iff_eq_zero_or_one.1 (h j b)).resolve_right fun o => ?_)
  rw [sum_congr rfl (g := fun i => if f i = 1 then 1 else 0) fun k m => by
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 (h k (mem_range.1 m)) with z | z <;> simp [z], sum_boole] at s
  have u : 1 < #{i ∈ range n | f i = 1} := one_lt_card.2 ⟨j, by simp [*], i, by simp [*], ne⟩
  have v : #{i ∈ range n | f i = 1} < p := by have := (card_filter_le (range n) (f · = 1)).trans_eq (card_range n); have := Big.low (p := p); omega
  have k := ZMod.val_cast_of_lt v; have := ZMod.val_one p
  have := ZMod.val_zero (n := p); rcases IsIdempotentElem.iff_eq_zero_or_one.1 s with z | z <;> rw [z] at k <;> omega
theorem sum_mapIdx {α} (f : ℕ → α → ZMod p) : ∀ l : List α, (l.mapIdx f).sum = ∑ n ∈ range l.length, l[n]?.elim 0 (f n)
  | [] => rfl
  | _ :: l => by rw [List.mapIdx_cons, List.sum_cons, sum_mapIdx, List.length_cons, sum_range_succ', add_comm]; rfl
theorem split_lt {a b} {P : ℕ → Prop} : (∀ i < b * a, P i) ↔ ∀ j < a, ∀ i < b, P (b * j + i) :=
  ⟨fun h j k i l => h _ (by nlinarith), fun h i l => Nat.div_add_mod i b ▸ h _ (Nat.div_lt_of_lt_mul l) _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_right (l.trans_le' (Nat.zero_le _))))⟩
namespace Region
variable {R : Region} (pos : 0 < R.rows ∧ 0 < R.high ∧ 0 < R.bits ∧ R.first + R.rows ≤ 8 * R.each)
local notation "H" => fun n t => u [Region.hot R + (Region.tiles R * n + t), Marks.row M]
local notation "D" => fun b d t => u [Region.number R + (Region.tiles R * (2 * b + d) + t), Marks.row M]
theorem hot_is {n t} : (R.hotAt M n t).1.val σ 0 ((R.hotAt M n t).2.map (Aff.val e)) = H (n.val e) (t.val e) := by simp [hotAt, Marks.word, add_assoc]
theorem number_is {k d t} : (R.numberAt M k d t).1.val σ 0 ((R.numberAt M k d t).2.map (Aff.val e)) = D (k.val e) (d.val e) (t.val e) := by
  simp [numberAt, Marks.word, add_assoc]
include pos
theorem lines_iff (len : 0 < R.shapes.length) (L : ℕ → ℕ → ZMod p) (each : ∀ n x, R.shapes[n]? = some x → 0 < x.bits ∧ ∀ e k,
    Term.val σ 0 e ⟨-1, x.piece.vars, x.piece.live M (var (fresh k 0))⟩ = -L n (e (fresh k 0))) : Bridge.Tidy (R.lines M) u ↔
    (∀ t < R.tiles, IsIdempotentElem (∑ n ∈ range R.shapes.length, H n t)) ∧
    (∀ t < R.tiles, ∀ b < R.bits, D b 0 t + D b 1 t + (R.shapes.mapIdx fun n x => if b < x.bits then H n t else 0).sum = 2) ∧
    ∀ n x, R.shapes[n]? = some x → (∀ y < 2 ^ x.bits, ∑ t ∈ range R.tiles, H n t * ∏ b ∈ range x.bits, D b (y / 2 ^ b % 2) t = L n y) ∧
      ∀ t < R.tiles, ∀ b < R.bits - x.bits, ∀ d < 2, H n t * D (x.bits + b) d t = H n t := by
  have T : 0 < R.tiles := Nat.mul_pos pos.1 pos.2.1
  rw [lines, tidy_zero, tidy_zero]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [ranging (j := 1) T]
    simp [Term.val, sumOver_cons, hot_is, fresh, Nat.sub_add_cancel len, none_left, IsIdempotentElem, sum_mul_sum, add_neg_eq_zero]
  · rw [ranging (j := 1) T]; refine forall₂_congr fun t _ => ?_; rw [ranging (j := 0) pos.2.2.1]; refine forall₂_congr fun b _ => ?_
    rw [← none_left (P := _ = 2)]; refine forall₂_congr fun e _ => ?_
    rw [sumT_cons, sumT_cons, show sumT σ _ (List.mapIdx _ _) 0 = (R.shapes.mapIdx fun n x => if b < x.bits then H n t else 0).sum from ?_]
    · simp [Term.val, sumOver_cons, number_is, fresh, sum_range_succ]; constructor <;> intro h <;> linear_combination h
    rw [sumT]; congr 1; refine List.ext_getElem (by simp) fun n a _ => ?_
    have := (each n _ (List.getElem?_eq_getElem (by simpa using a))).1
    simp [Term.val, sumOver_cons, hot_is, fresh, Nat.sub_add_cancel this]
  refine tidy_each.trans (forall₃_congr fun n x m => tidy_zero.trans (and_congr (numbered fun e he => ?_) ?_))
  · rw [sumT_cons, sumT_cons, (each n x m).2, label, show List.mapIdx _ (List.map var _) = (bitsOf x.bits).mapIdx fun k v => R.numberAt M (num k) (var v) (var (fresh (R.tiles - 1) 1)) from
      List.ext_getElem (by simp) (by simp)]
    erw [sum_labels (fs := [_]) (H n) (fun t b d => D b d t) T he (by simp [hot_is]) (by simp [number_is])]
    rw [sumT_nil, add_zero, add_neg_eq_zero]
  split_ifs with lt; swap; · exact iff_of_true nofun fun _ _ _ _ => by omega
  rw [tidy_zero, tidy_nil, and_true, ranging (j := 1) T]; refine forall₂_congr fun t _ => ?_
  rw [ranging (j := 0) (Nat.sub_pos_of_lt lt)]; refine forall₂_congr fun b _ => ?_
  rw [ranging (j := 2) two_pos]; simp [Term.val, one, hot_is, number_is, fresh, none_left, add_neg_eq_zero]
theorem marked_iff {W} (span : 0 < R.span) : Bridge.Tidy (R.marked M W) u ↔ ∀ q ∈ R.ranges, ∀ r < R.rows, ∀ h < R.high, ∀ card < 8, ∀ i < R.span,
    Between q.2.1 q.2.2 ((q.1.map (H · (R.high * r + h))).sum * u [W * card + i + R.span * h, R.dealt (R.first + r)]) := by
  refine List.forall_mem_map.trans (forall₂_congr fun q _ => ?_)
  rw [ranging (j := 1) pos.1]; refine forall₂_congr fun r a => ?_; rw [ranging (j := 2) pos.2.1]; refine forall₂_congr fun h _ => ?_
  rw [ranging (j := 5) (n := 8) (by omega)]; refine forall₂_congr fun card _ => ?_; rw [ranging (j := 6) span]; refine forall₂_congr fun i _ => ?_
  rw [← none_left (P := Between ..)]; refine forall₂_congr fun e _ => iff_of_eq (congrArg (Between _ _) ?_)
  rw [← List.sum_map_mul_right, sumT, List.map_map]; refine congrArg _ (List.map_congr_left fun n _ => ?_)
  have each : R.each - 1 + 1 = R.each := by omega
  simp only [comp, Term.val, deal, sumOver_cons, sumOver_nil, prodF_cons, hot_is, show (fresh (R.each - 1) 4).top + 1 = _ from each]
  rw [sum_congr rfl fun x _ => sum_congr rfl (g := fun y => if R.first + r = R.each * x + y then
    H n (R.high * r + h) * u [W * card + i + R.span * h, R.dealt (R.first + r)] else 0) fun y m => ?_,
    ← sum_range_mul (fun y => if R.first + r = y then _ else 0), sum_ite_eq, if_pos (mem_range.2 (by show _ < 8 * _; omega)), Int.cast_one, one_mul]
  replace m := mem_range.1 m
  simp only [entry, prodF_cons, prodF_nil, List.map_cons, List.map_nil, Head.val_tie, Head.val_leaf, Aff.val_add, Aff.val_scale, val_shift, val_var, val_num]
  simp [Aff.val, row, along, tile, fresh, update_apply]
  refine if_ctx_congr .rfl (fun k => ?_) fun _ => rfl
  rw [k, dealt, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt m, Nat.mod_eq_of_lt m, add_zero, add_assoc R.tree]
end Region
theorem yard_iff {Y R} (r : C.Running (u [·, C.row])) (wide : C.W = 2 ^ 25) (c : C.yard Y R) :
    Bridge.Tidy (R.lines C.M ++ R.marked C.M C.W) u ∧ (∀ x ∈ Y.rules, x.Holds C.row u) ↔ Y.Holds C.row u := by
  obtain ⟨tree, each, first, rows, span, high, hot, number, bits, shapes, ranges⟩ := R
  simp only [Site.yard, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true, List.all_eq_true, Option.any_eq_true, Option.all_eq_true, List.any_eq_true] at c
  obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, pos, len, few⟩, c⟩, sets, all⟩ := c
  obtain ⟨eq, c⟩ := List.forall₂_iff_get.1 (both_iff c)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.get_eq_getElem] at c
  have alike {P : ℕ → ℕ → Prop} : (∀ n x, shapes[n]? = some x → P n x.bits) ↔ ∀ n x, Y.shapes[n]? = some x → P n x.1 := by
    simp only [List.getElem?_eq_some_iff, forall_exists_index, forall_comm (α := Tiled), forall_comm (α := _ × _), forall_eq']
    exact ⟨fun h n l => (c n l (eq ▸ l)).1.1 ▸ h n _, fun h n l => (c n (eq ▸ l) l).1.1 ▸ h n _⟩
  have same b (f : ℕ → ZMod p) : (shapes.mapIdx fun n x => if b < x.bits then f n else 0) = Y.shapes.mapIdx fun n x => if b < x.1 then f n else 0 :=
    List.ext_getElem (by simp [eq]) fun n a b => by simp [(c n (by simpa using b) (by simpa using a)).1.1]
  have cell {t card low e} : Y.cell u t card low e = u [2 ^ 25 * card + (512 * low + e) + 512 * 2 ^ Y.tile * (t % Y.high),
    Y.tree + (Y.first + t / Y.high) / Y.each + 8 * ((Y.first + t / Y.high) % Y.each)] := by unfold Yard.cell; dsimp only; congr 2; ring; congr 1; ring
  rw [Bridge.Tidy, List.forall_mem_append, ← Bridge.Tidy, ← Bridge.Tidy, Region.marked_iff pos (by positivity), wide,
    Region.lines_iff pos (eq ▸ len) (fun n y => Y.shapes[n]?.elim 0 (·.2.1.sum C.row u (if y = · then 1 else 0))) fun n x m => ?_]; swap
  · obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 m; have k := c n (eq ▸ l) l
    exact ⟨k.1.1 ▸ k.1.2, fun e _ => by rw [live_val (M := C.M) r k.2, List.getElem?_eq_getElem (eq ▸ l)]; simp [Site.M]⟩
  dsimp only; rw [← eq]; simp only [same]
  erw [alike (P := fun n k => (∀ y < 2 ^ k, ∑ t ∈ range Y.tiles, Y.holds C.row u n k y t = Y.shapes[n]?.elim 0 (·.2.1.sum C.row u (if y = · then 1 else 0))) ∧
    ∀ t < Y.tiles, ∀ b < Y.bits - k, ∀ d < 2, Y.hotAt C.row u n t * Y.digit C.row u (k + b) d t = Y.hotAt C.row u n t)]
  have rules (any : ∀ t < Y.tiles, IsIdempotentElem (∑ n ∈ range Y.shapes.length, Y.hotAt C.row u n t)) : (∀ x ∈ Y.rules, x.Holds C.row u) ↔
      (∀ b < Y.bits, ∀ d < 2, ∀ t < Y.tiles, IsIdempotentElem (Y.digit C.row u b d t)) ∧ ∀ n < Y.shapes.length, ∀ t < Y.tiles, IsIdempotentElem (Y.hotAt C.row u n t) := by
    refine List.forall_mem_cons.trans (and_congr (split_lt.trans split_lt) ?_)
    split_ifs with o; swap; · exact List.forall_mem_singleton.trans split_lt
    simpa [o] using any
  have total {q} (m : q ∈ ranges) {t n} (a : ∀ n < Y.shapes.length, IsIdempotentElem (Y.hotAt C.row u n t))
      (b : IsIdempotentElem (∑ n ∈ range Y.shapes.length, Y.hotAt C.row u n t)) (k : n ∈ q.1) (o : Y.hotAt C.row u n t = 1) :
      (q.1.map (Y.hotAt C.row u · t)).sum = 1 := by
    have lt j (i : j ∈ q.1) := let ⟨_, z, _⟩ := (sets q m).2 j i; (List.getElem?_eq_some_iff.1 z).1
    rw [← List.sum_toFinset _ (sets q m).1.1, sum_eq_single_of_mem n (List.mem_toFinset.2 k) fun j i ne => only_one few a b (lt n k) (lt j (List.mem_toFinset.1 i)) ne o, o]
  refine ⟨fun ⟨⟨⟨any, pair, count⟩, marked⟩, k⟩ => ?_, fun h => ⟨⟨⟨h.any, h.pair, fun n x m => ⟨fun y l => by rw [h.counted n x m y l, m]; rfl, fun t l b a d z => ?_⟩⟩,
    fun q m i a j b card k e z => ?_⟩, (rules h.any).2 ⟨fun _ a _ b _ c => h.digit _ c _ a _ b, fun _ a _ b => h.hot _ b _ a⟩⟩⟩
  · replace k := (rules any).1 k
    refine ⟨fun _ a _ b => k.2 _ b _ a, any, fun _ c _ a _ b => k.1 _ a _ b _ c, pair, fun n x m y l => by rw [(count n x m).1 y l, m]; rfl,
      fun n x m z s t l o card a low b e d => ?_⟩
    obtain ⟨q, j, rfl, i⟩ := all (x, n) (List.mem_zipIdx_iff_getElem?.2 m) z s
    have := marked q j _ (Nat.div_lt_of_lt_mul (l.trans_eq (mul_comm ..))) _ (Nat.mod_lt t pos.2.1) card a (512 * low + e) (by omega)
    rw [Nat.div_add_mod] at this; erw [total j (fun _ b => k.2 _ b _ l) (any t l) i o] at this; rwa [cell, ← one_mul (u _)]
  · have lt := (List.getElem?_eq_some_iff.1 m).1
    obtain o | o := IsIdempotentElem.iff_eq_zero_or_one.1 (h.hot t l n lt); · rw [o, zero_mul]
    have := h.pair t l (x.1 + b) (by omega)
    rw [sum_mapIdx, sum_eq_zero fun j i => by
      by_cases y : j = n; · simp [y, m]
      cases Y.shapes[j]? <;> simp [only_one few (h.hot t l) (h.any t l) lt (mem_range.1 i) y o]] at this
    have two : (2 : ZMod p) ≠ 0 := fun y => by have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 y); have := Big.low (p := p); omega
    have bit d z := IsIdempotentElem.iff_eq_zero_or_one.1 (h.digit t l (x.1 + b) (by omega) d z)
    rw [o, one_mul]; obtain v | v := bit 0 two_pos <;> obtain w | w := bit 1 one_lt_two <;> rw [v, w] at this
    exacts [absurd (by linear_combination -this) two, absurd (by linear_combination -this) one_ne_zero, absurd (by linear_combination -this) one_ne_zero,
      by interval_cases d <;> assumption]
  have l : Y.high * i + j < Y.tiles := by rw [Yard.tiles]; nlinarith
  by_cases o : ∃ n ∈ q.1, Y.hotAt C.row u n (Y.high * i + j) = 1
  · obtain ⟨n, y, o⟩ := o; obtain ⟨x, v, w⟩ := (sets q m).2 n y
    have := h.ranged n x v _ w _ l o card k (e / 512) (by omega) _ (Nat.mod_lt e (by omega))
    rw [cell, Nat.div_add_mod, Nat.mul_add_div pos.2.1, Nat.mul_add_mod, Nat.div_eq_of_lt b, Nat.mod_eq_of_lt b] at this
    erw [total m (h.hot _ l) (h.any _ l) y o]; rwa [one_mul]
  erw [List.sum_eq_zero (List.forall_mem_map.2 fun n y => let ⟨_, v, _⟩ := (sets q m).2 n y
    (IsIdempotentElem.iff_eq_zero_or_one.1 (h.hot _ l n (List.getElem?_eq_some_iff.1 v).1)).resolve_right fun k => o ⟨n, y, k⟩), zero_mul]
  exact ⟨0, (sets q m).1.2.1, (sets q m).1.2.2, Int.cast_zero.symm⟩
end KL.Lots
