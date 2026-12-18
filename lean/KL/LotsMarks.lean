-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsMarks.lean: masks that other masks call for drop out of products, and the live numbers of a piece. -/
import KL.LotsKit
set_option linter.unusedSectionVars false
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
variable {p : ℕ} [Big p] {M : Marks} {W : World} {w : List ℕ → ℤ} {e : Env}
local notation "σ" w => fun (_ : ℕ) l => ((w l : ℤ) : ZMod p)
theorem Laws.Hold.more {A : Laws} {once : Rules} (h : A.Hold W) (small : ∀ n l, 2 * |W n l| < prime) (hold : once.Hold W) : (A.more once).Hold W := ⟨h.1, h.2.1, List.forall_mem_append.2 ⟨h.2.2, fun q m o => by
  obtain ⟨u, j, k⟩ := List.mem_filterMap.1 m; obtain ⟨⟨s, t⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; obtain ⟨y, i, b⟩ := List.mem_filterMap.1 j
  split at b; swap; · cases b
  obtain ⟨⟨rfl, r, -⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 b
  have z {ixs : List Ix} (t : ixs.map Ix.top = [0]) : vals (fun _ => 0) ixs = [0] := by
    have := vals_le (ixs := ixs) (l := [0]) ok_zero (by rw [t]; exact .cons le_rfl .nil); generalize vals _ _ = l at this; obtain _ | ⟨⟨⟩, ⟨⟩⟩ := this; rfl
  have := (hold _ ok_zero).zero _ i; have r' := congrArg (List.map (Aff.val fun _ => 0)) r; rw [affOf_vals, affOf_vals, z s] at r'
  simp only [Ex.val, z s, z t, ← r'] at this; dsimp only at o; rw [o] at this
  exact eq_of_small (this.neg_right.trans (dvd_of_eq (by ring))) (small ..) (by simp)⟩⟩
namespace Marks
theorem found {a g} (h : M.find a = some g) : g ∈ M.all.toList ∧ g.c ≤ a.c ∧ a.most ≤ g.c + g.top :=
  let ⟨a, b⟩ := Option.filter_eq_some_iff.1 h; ⟨Array.mem_toList_iff.2 (Array.mem_of_getElem? a), of_decide_eq_true b⟩
theorem marked {f a g} (h : M.mark f = some (a, g)) : M.find a = some g ∧ f.1.val (σ w) 0 (f.2.map (Aff.val e)) = w [a.val e, M.row] := by
  unfold mark at h; split at h; swap; · cases h
  obtain ⟨rfl, k⟩ := Option.ite_none_right_eq_some.1 h; obtain ⟨_, j, ⟨⟩⟩ := Option.map_eq_some_iff.1 k; exact ⟨j, by simp⟩
variable (h : M.Hold w)
include h
theorem run {g} (m : g ∈ M.all.toList) : ∃ k, ∀ x, g.c ≤ x → x ≤ g.c + g.top → w [x, M.row] = if x < k then 1 else 0 :=
  let ⟨k, r⟩ := (h.1 g m).1; ⟨g.c + k, fun x a b => by obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le a; simp [r i (by omega)]⟩
theorem led {z} : ∀ {n c}, M.leads z n c → w [c, M.row] = 1 → w [z, M.row] = 1
  | 0, _, k, o => of_decide_eq_true k ▸ o
  | n + 1, c, k, o => by
    simp only [leads, decide_eq_true_eq, Option.any_eq_true, List.any_eq_true] at k
    obtain rfl | ⟨g, a, rfl, x, m, k⟩ := k; exacts [o, led k ((h.1 g (found a).1).2 x m o)]
theorem implied_val (he : Ok e) {fs f} (c : M.implied fs f) : prodF (σ w) 0 (f :: fs) e = prodF (σ w) 0 fs e := by
  simp only [implied, decide_eq_true_eq, Option.any_eq_true, List.any_eq_true] at c
  obtain ⟨⟨b, F⟩, k, c⟩ := c; obtain ⟨k, v⟩ := marked (w := w) (p := p) (e := e) k; obtain ⟨m, lo, hi⟩ := found k; have := b.c_le e; have := b.val_le he
  rw [prodF_cons, v]; dsimp only at c
  obtain ⟨s, x, o, l⟩ | ⟨g, j, ⟨a, G⟩, u, c⟩ := c; · rw [show b.val e = F.c by omega, led h l (h.2 x o)]; simp
  obtain ⟨u, y⟩ := marked (w := w) (p := p) (e := e) u; obtain ⟨m', lo', hi'⟩ := found u; have := a.c_le e; have := a.val_le he
  obtain ⟨n, r⟩ := run h m'
  by_cases t : a.val e < n; swap
  · rw [show prodF (σ w) 0 fs e = 0 from List.prod_eq_zero (List.mem_map.2 ⟨g, j, by rw [y, r _ (by omega) (by omega), if_neg t, Int.cast_zero]⟩), mul_zero]
  dsimp only at c; obtain ⟨rfl, d, q⟩ | ⟨s, l⟩ := c; swap
  · rw [show b.val e = F.c by omega, led h l (by rw [r _ le_rfl (by omega), if_pos (by omega)])]; simp
  have : b.val e ≤ a.val e := by
    rw [b.val_weight e b.vars.toFinset (by simp), a.val_weight e (b.vars.toFinset ∪ a.vars.toFinset) (by simp +contextual)]
    exact add_le_add d ((sum_le_sum fun v m => Nat.mul_le_mul_right _ (q v (List.mem_toFinset.1 m))).trans (sum_le_sum_of_subset subset_union_left))
  rw [r _ (by omega) (by omega), if_pos (by omega)]; simp
theorem absorb_val (he : Ok e) : ∀ l done, prodF (σ w) 0 (M.absorb done l) e = prodF (σ w) 0 (done ++ l) e
  | [], _ => by simp [absorb]
  | f :: l, done => by rw [absorb, absorb_val he l, prodF_perm (List.perm_middle (a := f))]; split_ifs with c; exacts [(implied_val h he c).symm, rfl]
omit h in
theorem absorb_sub {f} : ∀ {l done}, f ∈ M.absorb done l → f ∈ done ++ l
  | [], _, m => by simpa [absorb] using m
  | g :: l, done, m => by have := absorb_sub (l := l) m; split_ifs at this <;> simp only [List.mem_append, List.mem_cons] at this ⊢ <;> tauto
theorem rest_at {τ : Leaves (ZMod p)} (low : ∀ i < far, τ i = fun l => (w l : ZMod p)) {D ts} (hD : Defs.Hold τ 0 D) (c : ∀ e, Ok e → sumT τ e (M.rest p D ts) 0 = 0) (he : Ok e) : sumT τ e ts 0 = 0 := by
  refine (thrice_iff hD (q := ⟨none, [], ts⟩) (Q := Nil)).1 (fun e he => ?_) e ⟨he, nofun⟩
  have := (Eqn.opened_iff (G := guide) (P := Nil) (Defs.hold_empty : Defs.Hold τ 0 _)).1 (fun e he => c e he.1) e ⟨he.1, nofun⟩
  refine .trans (sumT_map _ _ fun t _ => ?_).symm this
  split_ifs with k; swap; · rfl
  have same (t : Term) (k : ∀ i ∈ ids [t], i < far) : t.val τ 0 e = t.val (σ w) 0 e := by simpa using sumT_congr (e := e) (e' := e) (ρ := 0) [t] (fun i m => show τ i = (σ w) i from low i (k i m)) (fun _ _ => rfl) fun _ _ _ _ => rfl
  rw [same t k, same _ fun i m => k i (by simp only [ids, List.flatMap_singleton, List.mem_flatMap] at m ⊢; exact m.imp fun _ => .imp_left (absorb_sub (done := [])))]
  exact congrArg (_ * ·) (sumOver_congr _ he.1 fun x hx _ => absorb_val h hx ..)
attribute [local irreducible] rest in
theorem nil_at {τ : Leaves (ZMod p)} (low : ∀ i < far, τ i = fun l => (w l : ZMod p)) {D ts} (hD : Defs.Hold τ 0 D) (c : M.nil p D ts) (he : Ok e) : sumT τ e ts 0 = 0 := by
  refine rest_at h low hD (fun e he => ?_) he
  simp only [nil, decide_eq_true_eq, List.any_eq_true, Option.any_eq_true] at c
  obtain c | ⟨v, -, c⟩ := c; · rw [c, sumT_nil]
  obtain ⟨q, k, c⟩ := c _ (he v); have := (Eqn.sub_at («σ» := τ) (i := 0) k e).2.2
  rw [val_update_var, val_num, update_eq_self] at this; exact this ▸ rest_at h low Defs.hold_empty (fun _ _ => by rw [c, sumT_nil]) he
theorem nil_ok {N U D ts} (hD : Defs.Hold (plus N U (σ w)) 0 D) (c : M.nil p D ts) (he : Ok e) : sumT (plus N U (σ w)) e ts 0 = 0 := nil_at h (fun _ => plus_low) hD c he
theorem nil_low {ts} (c : M.nil p {} ts) (he : Ok e) : sumT (σ w) e ts 0 = 0 := nil_at h (fun _ _ => rfl) Defs.hold_empty c he
end Marks
/-- The masks lie at their places. -/
def Marks.Seat (M : Marks) (W : World) (w : List ℕ → ℤ) : Prop := M.Hold w ∧ ∀ g ∈ M.all.toList, ∀ i ≤ g.top, w [g.c + i, M.row] = W g.n [i]
def Count.on (x : Count) (W : World) : List ℕ := (List.range (x.top + 1)).filter fun i => x.mask.all (W · [x.first + x.step * i] = 1)
def Piece.numbers (s : Piece) (M : Marks) (W : World) : List ℕ := (s.axes.zip (s.counts M)).foldr (fun q l => (q.2.on W).flatMap fun i => l.map (q.1.weight * i + ·)) [s.base]
namespace Piece
variable {s : Piece} {bits : ℕ}
def countOf (M : Marks) (q : Axis × Var) : Count := (q.1.mask.bind fun k => (M.find ⟨k.1, [(k.2, q.2)]⟩).map fun g => ⟨g.n, k.1 - g.c, k.2, q.1.top⟩).getD ⟨none, 0, 0, q.1.top⟩
def along (M : Marks) (W : World) (base : ℕ) (l : List (Axis × Var)) : List ℕ := l.foldr (fun q l => ((countOf M q).on W).flatMap fun i => l.map (q.1.weight * i + ·)) [base]
theorem numbers_eq : s.numbers M W = along M W s.base s.named := by
  rw [numbers, show s.axes = s.named.map (·.1) from List.ext_getElem (by simp [named]) (by simp [named]), counts, List.zip_map', List.foldr_map]; rfl
theorem named_top : ∀ q ∈ s.named, q.2.top = q.1.top ∧ 2 ^ 55 + 99 ≤ q.2.name := fun q m => by obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.1 m; exact ⟨rfl, by simp [fresh]; omega⟩
theorem vars_high : ∀ v ∈ s.vars, 2 ^ 55 + 99 ≤ v.name := List.forall_mem_map.2 fun q m => (named_top q m).2
theorem vars_nodup : s.vars.Nodup := List.pairwise_iff_getElem.2 fun i j _ _ l h => by simp [vars, named, fresh] at h; omega
theorem length_numbers : (s.numbers M W).length = ((s.counts M).map (·.of W)).prod := by
  rw [numbers_eq, show s.counts M = s.named.map (countOf M) from rfl]; induction s.named with
  | nil => rfl
  | cons q l ih => simp only [along, List.foldr_cons, List.map_cons, List.prod_cons, List.length_flatMap, List.length_map] at ih ⊢; rw [ih, List.map_const', List.sum_replicate, Count.of, List.countP_eq_length_filter]; rfl
theorem numbers_lt (c : s.fits M bits) : ∀ y ∈ s.numbers M W, y < 2 ^ bits := fun y m => Nat.lt_of_le_of_lt (by
  have t := named_top (s := s); rw [numbers_eq] at m; unfold «at»; generalize s.named = l at m t; induction l generalizing y with
  | nil => simpa [along, Aff.most, Aff.val] using (List.mem_singleton.1 m).le
  | cons q l ih =>
    obtain ⟨i, a, m⟩ := List.mem_flatMap.1 m; obtain ⟨z, j, rfl⟩ := List.mem_map.1 m; have := ih z j fun x u => t x (.tail _ u)
    have k : (countOf M q).top = q.1.top := by unfold countOf; cases q.1.mask <;> [rfl; (simp only [Option.bind_some]; cases M.find _ <;> rfl)]
    have := Nat.mul_le_mul_left q.1.weight (Nat.le_of_lt_succ (List.mem_range.1 (List.mem_filter.1 a).1))
    simp only [Aff.most, Aff.val, List.map_cons, List.sum_cons, (t q (.head _)).1, k] at *; omega) (of_decide_eq_true c).1
theorem along_sum (h : M.Seat W w) (base) : ∀ (l : List (Axis × Var)) (g : ℕ → ZMod p) {e}, Ok e → (l.map (·.2)).Nodup → (∀ q ∈ l, q.2.top = q.1.top ∧ ∀ k ∈ q.1.mask, M.find ⟨k.1, [(k.2, q.2)]⟩ ≠ none) →
    sumOver (l.map (·.2)) (fun x => g (Aff.val x ⟨base, l.map fun q => (q.1.weight, q.2)⟩) * prodF (σ w) 0 (l.filterMap fun q => q.1.mask.map fun k => M.word ⟨k.1, [(k.2, q.2)]⟩) x) e = ((along M W base l).map g).sum
  | [], _, _, _, _, _ => by simp [along, Aff.val]
  | (x, v) :: l, g, e, he, n, t => by
    obtain ⟨a, n⟩ := List.nodup_cons.1 n; obtain ⟨⟨top, k⟩, t⟩ := List.forall_mem_cons.1 t; dsimp only at top k a
    have flat (P : ℕ → Bool) (f : ℕ → List ℕ) (n) : ((((List.range n).filter P).flatMap f).map g).sum = ∑ i ∈ range n, (if P i then 1 else 0) * ((f i).map g).sum := by
      induction n with | zero => rfl | succ n ih => rw [sum_range_succ, ← ih, List.range_succ]; cases u : P n <;> simp [u]
    rw [List.map_cons, sumOver_cons, along, List.foldr_cons, Count.on, flat, top, show (countOf M (x, v)).top = x.top by unfold countOf; cases x.mask <;> [rfl; (simp only [Option.bind_some]; cases M.find _ <;> rfl)]]
    refine sum_congr rfl fun i m => ?_
    have le : i ≤ v.top := top ▸ Nat.le_of_lt_succ (mem_range.1 m)
    rw [List.map_map, ← along, ← along_sum h base l _ (he.update le) n t, ← sumOver_mul]
    refine sumOver_ext _ _ fun y u => ?_
    have u : y v = i := (u v a).trans (update_self ..)
    rw [mul_left_comm, comp, show Aff.val y _ = x.weight * i + Aff.val y ⟨base, l.map fun q => (q.1.weight, q.2)⟩ by simp [Aff.val, u, add_left_comm]]; congr 1
    cases o : x.mask; · simp [o, countOf]
    rename_i z; obtain ⟨G, f⟩ := Option.ne_none_iff_exists'.1 (k z o); obtain ⟨b, lo, hi⟩ := Marks.found f; obtain ⟨j, r⟩ := (h.1.1 G b).1
    have := Nat.mul_le_mul_left z.2 le; simp [Aff.most, Aff.val] at lo hi
    have s := h.2 G b (z.1 - G.c + z.2 * i) (by omega); have r := r (z.1 - G.c + z.2 * i) (by omega); rw [s] at r; rw [show G.c + _ = z.1 + z.2 * i by omega] at s
    simp [o, countOf, f, Marks.word, Aff.val, u, num, s, r]
theorem any_sum (h : M.Seat W w) (c : s.fits M bits) (g : ℕ → ZMod p) (he : Ok e) : sumOver s.vars (fun x => g (s.at.val x) * prodF (σ w) 0 (s.masks M) x) e = ((s.numbers M W).map g).sum :=
  numbers_eq (s := s) ▸ along_sum h _ _ g he vars_nodup fun q m => ⟨(named_top q m).1, fun k o z => by
    simpa [Marks.mark, Marks.word, z] using List.all_eq_true.1 (of_decide_eq_true c).2 _ (List.mem_filterMap.2 ⟨q, m, congrArg _ o⟩)⟩
theorem live_sum (h : M.Seat W w) (c : s.fits M bits) {y : Aff} (low : ∀ v ∈ y.vars, v.name < 2 ^ 55 + 99) (he : Ok e) : sumOver s.vars (prodF (σ w) 0 (s.live M y)) e = (s.numbers M W).count (y.val e) := by
  refine .trans (sumOver_ext _ _ fun x u => ?_) ((any_sum h c (if y.val e = · then 1 else 0) he).trans ?_)
  · simp [live, y.congr fun v m => u v fun k => (low v m).not_ge (vars_high v k)]
  induction s.numbers M W with | nil => simp | cons a l ih => simp [ih, List.count_cons, add_comm, eq_comm (a := a)]
theorem masks_sum (h : M.Seat W w) (c : s.fits M bits) (he : Ok e) : sumOver s.vars (prodF (σ w) 0 (s.masks M)) e = (s.numbers M W).length := by simpa using any_sum (p := p) h c (fun _ => 1) he
end Piece
end KL.Lots
