-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Kit
/- A layout in normal form that passes holds all tensors in the format whose masks meet its demands. The proof follows KL/LotsOk. -/
set_option linter.unusedSectionVars false
namespace KL.Lots.Site
open Finset Function _root_.KL.Even Spec Bridge
open scoped Ev
variable {p : ℕ} [Big p] {C : Site} {W : World} {e : Env} {w v : List ℕ → ℤ}
local notation "σ" w => fun (_ : ℕ) l => ((w l : ℤ) : ZMod p)
attribute [local irreducible] nil nilEx
theorem read_at {E n y} {τ : Leaves (ZMod p)} (f : List.find? (·.n = n) E = some y) (c : ∀ t ∈ y.body, t.free ⊆ y.groups.flatten) (he : Ok e) : Bridge.read E τ n ((y.groups.map radix).map (Aff.val e)) = sumT τ e y.body 0 := by
  have (gs : List (List Var)) : (gs.zipWith Even.digits ((gs.map radix).map (Aff.val e))).flatten = gs.flatten.map e := by induction gs <;> simp_all [digits_radix he]
  have ins : List.Forall₂ (fun g i => i < volume (tops g)) y.groups ((y.groups.map radix).map (Aff.val e)) := by simp [List.forall₂_map_right_iff, List.forall₂_same, radix_lt he]
  simp only [Bridge.read, f, Option.elim, this, if_pos ins]
  exact sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t m v hv => envAt_map e (c t m hv)
/-- A term is its entry times its cover. -/
theorem spot_val {x s k} (c : C.spotted x s) (seat : C.M.Seat W w) (tiles : ∀ R ∈ C.regions, (R.fits C.M C.W ∧ (R.demand C.M).Met W) ∧ R.Labelled C.M W w ∧ R.Gathers C.M W w v C.W) {val : List ℕ → ℤ}
    (put : ∀ e, Ok e → let s := C.H.plot s; prodF (σ C.P.r.entry) 0 s.fs e ≠ 0 → let l := [s.a.val e, s.b.val e]; v l = val ((x.groups.map radix).map (Aff.val e)) ∧ (List.Forall₂ (· ≤ ·) l [C.columns, C.rows] → w l = v l)) (he : Ok e) :
    (C.H.term k s).val (σ w) 0 e = k * val ((x.groups.map radix).map (Aff.val e)) * (C.H.covering s).val (σ w) 0 e := by
  simp only [spotted, decide_eq_true_eq] at c; obtain ⟨ties, out, -, c⟩ := c
  replace out : ∀ h ∈ x.groups.map radix, ∀ v ∈ h.vars, v ∉ s.bound := List.forall_mem_map.2 fun g m v j => out v (List.mem_flatten.2 ⟨g, m, vars_radix g ▸ j⟩)
  generalize x.groups.map radix = head at *
  have at' {x : ZMod p} (y) (u : ∀ v ∉ s.bound, y v = e v) (k : prodF (σ C.P.r.entry) 0 s.ties y ≠ 0 → x = val (head.map (Aff.val y))) : prodF (σ w) 0 (s.ties ++ s.masks) y * x = val (head.map (Aff.val e)) * prodF (σ w) 0 (s.ties ++ s.masks) y := by
    by_cases o : prodF (σ w) 0 s.ties y = 0; · simp [o]
    rw [k (by rwa [ties_val ties _ (σ w)]), mul_comm, List.map_congr_left fun h m => Aff.congr h fun v j => u v (out h m v j)]
  unfold Plan.term Plan.covering Plan.plot at *
  cases h : C.H.tiled s with
  | none =>
    simp only [h, Term.val, Int.cast_one, one_mul, mul_assoc, ← sumOver_mul, decide_eq_true_eq] at c put ⊢
    refine sumOver_congr _ he fun y hy u => congrArg _ ?_
    rw [prodF_append, ← at' y u fun o => congrArg _ (((put y hy o).2 (.cons ((Aff.val_le hy _).trans c.1) (.cons ((Aff.val_le hy _).trans c.2) .nil))).trans (put y hy o).1)]; simp
  | some q =>
    obtain ⟨R, x, n, ds⟩ := q
    simp only [h, Term.val, Int.cast_one, one_mul, mul_assoc, ← sumOver_mul, decide_eq_true_eq, sumOver_append, prodF_append_fun (s.ties ++ s.masks), List.cons_append, varsOf_cons, List.forall_mem_append, List.forall_mem_flatMap] at c put ⊢
    simp only [Plan.tiled, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨j, _⟩, -, _, m, _, k, rfl, rfl, rfl⟩ := h; obtain ⟨⟨f, met⟩, l, g⟩ := tiles _ (Array.mem_toList_iff.2 (Array.mem_of_getElem? m))
    refine sumOver_congr _ he fun y hy u => ?_
    have left (bs : List Var) (high : ∀ v ∈ bs, 2 ^ 55 ≤ v.name) (f) := sumOver_mul_left bs (prodF (σ w) 0 (s.ties ++ s.masks)) f y fun y' o => prodF_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun v m => o v fun k => (high v k).not_gt (c.2.2 v m)
    rw [sumOver_mul, sumOver_mul, sumOver_mul, left _ (by simp [Region.row, Region.along, Region.deal, fresh]), left _ fun v m => le_trans (by omega) (Piece.vars_high v m), show C.H.M = C.M from rfl, show C.H.P.W = C.W from rfl, Region.read_ok f met l g k c.1 c.2.1 hy,
      Piece.live_sum seat (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true f).2 _ (List.mem_of_getElem? k))).2.2 (fun v m => let ⟨d, a, b⟩ := spelled_low m; (c.2.1 d (.tail _ (.tail _ a)) v b).trans (by omega)) hy,
      ← mul_assoc (val _ : ZMod p), ← at' y u fun o => congrArg _ (put y hy o).1]
    simp only [Aff.val_add, Aff.val_scale, val_num, show C.H.P.W = C.W from rfl]; ring
theorem gates_val {V : World} (a : Ex) : ∀ u : Gates, (gates u a).val V e = (gates u 1).val V e * a.val V e
  | [] => (one_mul _).symm | _ :: u => (congrArg (_ * ·) (gates_val a u)).trans (mul_assoc ..).symm
theorem found {ones uses} (c : C.Passes p ones uses) {x} (m : x ∈ C.lots.toList) : (C.lots.toList.map C.entry).find? (·.n = x.n) = some (C.entry x) := by
  have each x m := (of_decide_eq_true (Tree.all_mem c.lots x m)).1.1
  obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun y : Entry => y.n = x.n).2 ⟨_, List.mem_map_of_mem (f := C.entry) m, decide_eq_true rfl⟩)
  have n := of_decide_eq_true (List.find?_some f :); obtain ⟨x', m', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some f)
  rw [f, (sorted c.ordered).one x' m' x m (by rw [← (each _ m').2, ← (each _ m).2, show x'.n = x.n from n])]
/-- The word holds the tensors, and keeps the lines. -/
structure Holds (C : Site) (p : ℕ) (W : World) (w : List ℕ → ℤ) : Prop where
  clipped l : ¬List.Forall₂ (· ≤ ·) l [C.columns, C.rows] → w l = 0
  masks : C.M.Hold w
  labels : ∀ q ∈ C.H.lines, Keeps w p q
  lines l : C.line p l → Keeps w p l.said
  lots : ∀ x ∈ C.lots.toList, x.groups.flatten.Nodup ∧ ∀ e, Ok e → (sumT (fun _ l => (w l : ZMod p)) e (C.entry x).body 0).valMinAbs = W x.n ((x.groups.map radix).map (Aff.val e))
theorem held {uses} {once : Rules} {A : Laws} (pr : (p : ℤ) = prime) (c : C.Passes p A.ones uses) (rules : C.zero.flatten ⊆ once.zero ∧ C.within.flatten ⊆ once.within) (laws : C.runs.flatten ⊆ A.runs ∧ C.needs.flatten ⊆ A.needs)
    (small : ∀ n l, 2 * |W n l| < prime) (hold : once.Hold W) (law : A.Hold W) (met : ∀ d ∈ C.demands, d.Met W) (used : Used uses C.free W.weights) :
    ∃ w, C.Holds p W w := by
  have S := sorted c.ordered; have apart := S.apart; have lays x := found c (x := x); generalize List.map _ _ = laid at lays
  obtain ⟨o, each, uses', marks, pages, regions, labels⟩ := c
  replace each := Tree.all_mem each; replace marks := Tree.all_mem marks
  simp only [ordered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at o; obtain ⟨⟨⟨-, count, none⟩, -⟩, pos, wide, row, ones⟩ := o
  replace none (x : ℕ × ℕ × ℕ) m : x.2.2 ≠ 0 := of_decide_eq_true (Tree.all_mem none x m)
  simp only [lot, decide_eq_true_eq, List.all_eq_true] at each
  simp only [region, paged, decide_eq_true_eq, List.all_eq_true, List.mem_range] at regions pages labels
  obtain ⟨items, hi⟩ : ∃ l, l = C.lots.toList.flatMap fun x => x.spots.map (x, ·) := ⟨_, rfl⟩
  have item {i} : i ∈ items ↔ i.1 ∈ C.lots.toList ∧ i.2 ∈ i.1.spots := by
    simp only [hi, List.mem_flatMap, List.mem_map]; exact ⟨fun ⟨_, a, _, b, c⟩ => c ▸ ⟨a, b⟩, fun h => ⟨_, h.1, _, h.2, rfl⟩⟩
  rw [show List.flatMap _ _ = items.map (·.2.1) by simp [hi, List.map_flatMap, comp_def]] at count; clear hi
  obtain ⟨len, count⟩ := counts_ok count; rw [zero_add, List.length_map] at len
  have nth {i : Lot × ℕ × ℤ × Spot} {k : ℕ} (h : items[k]? = some i) : i.2.1 = k := count (_, k) (List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, h]; rfl))
  have at' {x s} (a : x ∈ C.lots.toList) (b : s ∈ x.spots) : items[s.1]? = some (x, s) := let ⟨_, h⟩ := List.getElem?_of_mem (item (i := (x, s)).2 ⟨a, b⟩); nth h ▸ h
  have lab : C.H.labels.length = 2 * C.regions.length + C.pages.length := by simp [Plan.labels, Plan.runs, H, List.length_flatMap, mul_comm]
  rw [← lab, ← len] at regions; rw [← len] at labels
  have ranged {x r} (k : C.range x = some r) l (hl : List.Forall₂ (· ≤ ·) l (tops (C.entry x).axes)) : r.1 ≤ W x.n l ∧ W x.n l ≤ r.2 := by
    obtain ⟨q, j, rfl⟩ := Option.map_eq_some_iff.1 k; obtain ⟨j, s⟩ := Option.filter_eq_some_iff.1 j; obtain ⟨n, s⟩ := of_decide_eq_true s; obtain ⟨_, -, j⟩ := Option.bind_eq_some_iff.1 j
    obtain ⟨e, he, rfl⟩ := Entry.spanned s hl; exact n ▸ (hold e he).within q (rules.2 (picked j))
  have fit {R j} (m : (R, j) ∈ C.regions.zipIdx) : R.fits C.M C.W := decide_eq_true ⟨(regions _ m).1.1, List.all_eq_true.2 fun x k => have := (regions _ m).1.2 x k; decide_eq_true ⟨this.1, this.2.1, (fits_ok S this.2.2).1⟩⟩
  let val (i : Lot × ℕ × ℤ × Spot) (l : List ℕ) := if List.Forall₂ (· ≤ ·) l (tops (C.entry i.1).axes) then digit (i.1.spots.length = 2) i.2.2.1 (W i.1.n l) else 0
  have up (a : Aff) : (down a).ms.Pairwise (·.1 ≥ ·.1) := have : Std.Total fun a b : ℕ × Var => a.1 ≥ b.1 := ⟨fun _ _ => le_total ..⟩; have : IsTrans _ fun a b : ℕ × Var => a.1 ≥ b.1 := ⟨fun _ _ _ a b => b.trans a⟩; List.pairwise_insertionSort _ _
  obtain ⟨w, v, put, ⟨tiles, paged⟩, vrest, wrest⟩ := Plan.word (p := p) (H := C.H) (W := W) (cs := items.map fun i => (C.plot i.2.2.2, i.1.groups.map radix)) (fun k l => items[k]?.elim 0 (val · l)) apart none wide row
    (by rw [List.zipIdx_map]; exact List.forall_mem_map.2 fun q m => have k := List.mem_zipIdx_iff_getElem?.1 m; have i := item.1 (List.mem_of_getElem? k); placed_ok S (up _) (up _) (nth k ▸ ((each _ i.1).2.2 _ i.2).1))
    (fun q m => by
      rw [List.length_map]; obtain ⟨_, -, r⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx m); exact placed_ok S (by simp [← r, shift]) (by simp [← r, num]) (labels q m))
    fun q m => by rw [List.length_map]; exact ⟨fit m, fun r k => ((regions q m).2.1 r k).imp_right S.owner⟩
  rw [List.length_map] at vrest wrest
  replace put {x s} (a : x ∈ C.lots.toList) (b : s ∈ x.spots) (e he z) := put ((C.plot s.2.2, x.groups.map radix), s.1) (List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, at' a b]; rfl)) e he z
  simp only [plot, down_val] at put
  have looked {n x} (h : C.look n = some x) : x ∈ C.lots.toList := Tree.last_mem h
  have mark {g} (m : g ∈ C.M.all.toList) : ((g.n, g.top) ∈ A.runs ∧ ∀ c ∈ g.next, ∃ g' ∈ C.M.all.toList, g'.c = c ∧ (g.n, g'.n) ∈ A.needs) ∧ ∃ x ∈ C.lots.toList, ∃ k s, x.spots = [(g.item, k, s)] ∧ (x.n = g.n ∧ s.tile = .none ∧ s.ties = [] ∧ s.b = num C.row) ∧
      tops (C.entry x).axes = [g.top] ∧ ∀ j ≤ g.top, ∃ e, Ok e ∧ (x.groups.map radix).map (Aff.val e) = [j] ∧ s.a.val e = g.c + j := by
    obtain ⟨q, m, rfl⟩ := List.mem_map.1 m; have := marks q ‹_›
    simp only [marked, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true, List.any_eq_true] at this; obtain ⟨a, b, x, f, k⟩ := this
    refine ⟨⟨laws.1 (picked a), fun c u => let ⟨g, i, j, _, _, n⟩ := b c u; ⟨g, (Marks.found (S.find i)).1, j, laws.2 (picked n)⟩⟩, x, looked f, ?_⟩
    split at k; swap; · cases k
    simp only [decide_eq_true_eq] at k; obtain ⟨⟨rfl, k⟩, form⟩ := k; refine ⟨_, _, ‹_›, k, ?_⟩
    obtain ⟨z, h, s⟩ | ⟨u, -, h, z, s⟩ := form
    · exact ⟨by simp [entry, Entry.axes, h, z, tops, volume], fun j hj => ⟨_, ok_zero, by simp [h]; omega, by rw [s, val_num]; omega⟩⟩
    · exact ⟨by simp [entry, Entry.axes, h, z, tops, volume], fun j hj => ⟨_, ok_zero.update (v := u) (z ▸ hj), by simp [h, volume, tops], by simp [s]⟩⟩
  have sits (g) (m : g ∈ C.M.all.toList) (j) (hj : j ≤ g.top) : w [g.c + j, C.row] = W g.n [j] := by
    obtain ⟨-, x, i, k, s, sp, ⟨n, flat, ties, r⟩, t, form⟩ := mark m; obtain ⟨e, he, a, y⟩ := form j hj
    have b : (g.item, k, s) ∈ x.spots := sp ▸ .head _
    have u := put i b e he; have z := (of_decide_eq_true ((each x i).2.2 _ b).2).2.2.2
    simp only [Plan.plot, Plan.tiled, flat, Option.bind_none, ties, r, a, y, at' i b, val_num, decide_eq_true_eq] at u z
    replace u := u (by simp)
    simpa [val, t, hj, sp, digit, n] using (u.2 (.cons (y ▸ (Aff.val_le he _).trans z.1) (.cons row .nil))).trans u.1
  have seat : C.M.Seat W w := ⟨⟨fun g m => ⟨(law.1 _ (mark m).1.1).imp fun k h j hj => (sits g m j hj).trans (h j hj), fun c k o => by
      obtain ⟨g', f, rfl, n⟩ := (mark m).1.2 c k; exact (sits g' f 0 (by omega)).trans (law.2.2 _ n ((sits g m 0 (by omega)).symm.trans o))⟩,
    fun c k => by obtain ⟨g, f, rfl, n⟩ := ones c k; exact (sits g (Marks.found (S.find f)).1 0 (by omega)).trans (law.2.1 _ n)⟩, sits⟩
  have nr {R} (m : R ∈ C.regions) := List.mem_zipIdx_iff_getElem? (x := (R, _)).2 (List.getElem?_of_mem m).choose_spec
  simp only [demands, List.forall_mem_append, List.forall_mem_map] at met
  replace met : (∀ R ∈ C.regions, (R.demand C.M).Met W) ∧ ∀ G ∈ C.pages, (G.demand C.M).Met W :=
    ⟨fun R m => by rw [Region.demand, List.map_congr_left fun x k => (fits_ok S ((regions _ (nr m)).1.2 x k).2.2).2]; exact met.1 R m,
      fun G m => by rw [Pages.demand, List.map_congr_left fun x k => (fits_ok S ((pages G m).2 x k)).2]; exact met.2 G m⟩
  have spans {k r} (s : C.span k r) : k < items.length + C.H.labels.length ∧ ∀ l, C.P.Owns (k + 2) l → r.1 ≤ v l ∧ v l ≤ r.2 := by
    simp only [span, Option.any_eq_true, decide_eq_true_eq, List.any_eq_true, ← lab, ← len] at s
    have got {i} (hk : items[k]? = some i) (z : r.1 ≤ 0 ∧ 0 ≤ r.2) (h : ∀ y, List.Forall₂ (· ≤ ·) y (tops (C.entry i.1).axes) → r.1 ≤ digit (i.1.spots.length = 2) i.2.2.1 (W i.1.n y) ∧ digit (i.1.spots.length = 2) i.2.2.1 (W i.1.n y) ≤ r.2) :
        k < items.length + C.H.labels.length ∧ ∀ l, C.P.Owns (k + 2) l → r.1 ≤ v l ∧ v l ≤ r.2 := by
      have lt := (List.getElem?_eq_some_iff.1 hk).1
      refine ⟨by omega, fun l o => (vrest l).elim (· ▸ z) fun ⟨k', o', u⟩ => ?_⟩
      obtain rfl : k = k' := Nat.add_right_cancel (Estates.Owns.one apart o o')
      obtain ⟨y, u⟩ := (if_pos lt ▸ u :); rw [u, hk, Option.elim]; unfold val; split_ifs with j; exacts [h y j, z]
    obtain ⟨z, s⟩ | ⟨x, i, y, j, rfl, s | ⟨z, g, m, u⟩⟩ := s
    · refine ⟨s.2, fun l o => (vrest l).elim (by omega) fun ⟨k', o', u⟩ => ?_⟩
      rw [if_neg (by have := Estates.Owns.one apart o o'; omega)] at u; omega
    · obtain ⟨z, s⟩ := of_decide_eq_true s; refine got (at' (Tree.last_mem i) j) z fun l u => ?_
      split_ifs at s with t; · simp only [digit, t, decide_true, if_true]; omega
      obtain ⟨r, hr, s⟩ := (Option.any_eq_true ..).1 s; have := ranged hr l u; replace s := of_decide_eq_true s
      unfold digit at s ⊢; dsimp only; split_ifs at s ⊢ <;> first | omega | exact absurd ⟨of_decide_eq_true ‹_›, ‹_›⟩ t
    · obtain ⟨⟨run, -⟩, x', i', k, s, sp, ⟨n, -⟩, t, -⟩ := mark (Marks.found (S.find m)).1
      refine got (u ▸ at' (s := (g.item, k, s)) i' (sp ▸ .head _)) (by omega) fun y u => ?_
      rw [t] at u; obtain _ | ⟨u, ⟨⟩⟩ := u; obtain ⟨_, h⟩ := law.1 _ run; rw [digit, if_neg (by simp [sp]), n, h _ u]; split_ifs <;> omega
  have rest {a b : Aff} {q : ℤ × ℤ} (z : q.1 ≤ 0 ∧ 0 ≤ q.2) (c : (C.owner a b).any fun k => k = 1 ∨ C.span (k - 2) q) {e} (he : Ok e) : q.1 ≤ w [a.val e, b.val e] ∧ w [a.val e, b.val e] ≤ q.2 := by
    obtain ⟨k, o, c⟩ := (Option.any_eq_true ..).1 c; replace c := of_decide_eq_true c; replace o := Estates.owns he (S.owner o)
    obtain u | ⟨-, u | ⟨j, u, o'⟩⟩ := wrest [a.val e, b.val e]; · exact u ▸ z
    · obtain y | ⟨j, o', -⟩ := vrest [a.val e, b.val e]; · exact u ▸ y ▸ z
      obtain rfl := Estates.Owns.one apart o o'; exact u ▸ (spans (c.resolve_left (by omega))).2 _ o
    obtain rfl := Estates.Owns.one apart o o'; exact absurd (spans (c.resolve_left (by omega))).1 u.not_gt
  have lines : ∀ q ∈ C.H.lines, Keeps w p q := by
    simp only [Plan.lines, List.forall_mem_append, List.forall_mem_flatMap]
    refine ⟨fun R m => ⟨Region.lines_ok seat (fit (nr m)) (met.1 R m) (tiles R m).1, Region.marked_ok (fit (nr m)) (tiles R m).1 (tiles R m).2 fun q k => ⟨((regions _ (nr m)).2.2.2 q k).1, fun n j => ?_⟩⟩,
      fun G m => Pages.lines_ok seat (decide_eq_true ⟨(pages G m).1, List.all_eq_true.2 fun x k => (fits_ok S ((pages G m).2 x k)).1⟩) (met.2 G m) (paged G m)⟩
    obtain ⟨x, u, s⟩ := (Option.any_eq_true ..).1 (((regions _ (nr m)).2.2.2 q k).2 n j); refine ⟨x, u, fun c hc i h y hy => (spans s).2 _ ?_⟩
    show C.P.Owns _ [C.W * c + i, _]
    simpa [Aff.val, fresh, shift] using Estates.owns (((ok_zero.update (v := fresh 7 0) (Nat.le_of_lt_succ hc)).update (v := fresh (R.span - 1) 1) (Nat.le_sub_one_of_lt h)).update (v := fresh (2 ^ x.bits - 1) 2) (Nat.le_sub_one_of_lt hy)) (S.owner ((regions _ (nr m)).2.2.1 x (List.mem_of_getElem? u)))
  let U := Bridge.read laid (σ w)
  have kind {x} (m : x ∈ C.lots.toList) : x.n = ⟨.weight, x.n.layer, x.n.key⟩ := by rw [← (each x m).1.1.1]
  have alike {E : List Entry} (sub : ∀ y ∈ E, y.n.kind = .weight → ∃ x ∈ C.lots.toList, y = C.entry x) {x} (m : x ∈ C.lots.toList) (i : C.entry x ∈ E) : Bridge.read E (σ w) x.n = U x.n := by
    obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := fun y : Entry => y.n = x.n).2 ⟨_, i, decide_eq_true rfl⟩); have n := of_decide_eq_true (List.find?_some f :)
    obtain ⟨x', m', rfl⟩ := sub y (List.mem_of_find?_eq_some f) (n ▸ (each x m).1.1.1); have g := lays x' m'; rw [show x'.n = x.n from n] at g
    funext l; simp only [U, Bridge.read, f, g]
  have unit {n : ℤ} (s : 2 * |n| < prime) (d : prime ∣ n) : n = 0 := Int.eq_zero_of_abs_lt_dvd d (by omega)
  have prime' : Prime prime := pr ▸ Nat.prime_iff_prime_int.1 Big.prime
  have agree (r) : ∀ x ∈ C.lots.toList, x.rank < r → ∀ l, List.Forall₂ (· ≤ ·) l (tops (C.entry x).axes) → Bridge.least U x.n l = W x.n l := by
    induction r with | zero => nofun | succ r ih => ?_
    intro x m hr l hl
    have some {y : Ex} {z} (k : z ∈ C.known y) : z ∈ C.lots.toList := let ⟨_, _, k⟩ := List.mem_filterMap.1 k; looked k
    have sub {y : Ex} {h : Entry} (u : h.n.kind = .weight → h = C.entry x) : ∀ z ∈ h :: (C.known y).map C.entry, z.n.kind = .weight → ∃ x ∈ C.lots.toList, z = C.entry x :=
      List.forall_mem_cons.2 ⟨fun k => ⟨x, m, u k⟩, List.forall_mem_map.2 fun z k _ => ⟨z, some k, rfl⟩⟩
    have early {y : Ex} (c : C.earlier x y) {h : Entry} (u : h.n.kind = .weight → h = C.entry x) {e} (he : Ok e) : y.val (Bridge.least (Bridge.read (h :: (C.known y).map C.entry) (σ w))) e = y.val W e := have c := of_decide_eq_true c
      val_inside (List.forall_mem_map.2 fun z k l hl => by
        rw [← show _ = W (C.entry z).n l from ih z (some k) (by have := c.2.2 z k; omega) l hl]; exact congrArg (ZMod.valMinAbs <| · l) (alike (sub u) (some k) (.tail _ (List.mem_map_of_mem k)))) y c.1 c.2.1 he
    obtain ⟨⟨-, nd, fr⟩, c, sp⟩ := each x m
    cases k : x.rule <;> simp only [k, Option.any_eq_true, decide_eq_true_eq] at c; swap
    · obtain ⟨y, j, c⟩ := c; split at c; swap; · cases c
      obtain ⟨⟨rfl, s, i⟩, z⟩ := of_decide_eq_true c; obtain ⟨e, he, rfl⟩ := Entry.spanned s hl
      have := dvd_sub (nilEx_ok S seat.1 pr z he) ((hold e he).zero _ (rules.1 (picked j))); simp only [Ex.val, early i (fun _ => rfl) he, add_sub_add_right_eq_sub] at this
      rw [Bridge.least, alike (sub fun _ => rfl) m (.head _)] at this
      exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd this (by have := small x.n (vals e ‹_›); have := least_small pr (U x.n (vals e ‹_›)); unfold Bridge.least; grind))
    obtain ⟨⟨no, c⟩, why⟩ := c
    obtain ⟨e, he, rfl⟩ := exists_groups (axes_iff.1 hl) nd
    have term (s) (j : s ∈ x.spots) : (C.H.term s.2.1 s.2.2).val (σ w) 0 e = (s.2.1 * digit (x.spots.length = 2) s.2.1 (W x.n ((x.groups.map radix).map (Aff.val e))) : ℤ) := by
      rw [spot_val (val := val (x, s)) (sp s j).2 seat (fun R m => ⟨⟨fit (nr m), met.1 R m⟩, tiles R m⟩) (fun y hy z => by have := put m j y hy z; rwa [at' m j] at this) he, Int.cast_mul]
      rw [show val _ _ = _ from if_pos hl]
      by_cases o : W x.n ((x.groups.map radix).map (Aff.val e)) = 0; · rw [show W x.n _ = 0 from o]; simp [digit]
      refine (congrArg _ ?_).trans (mul_one _)
      obtain why | why := why; · rw [why s j]; simp [Term.val]
      obtain ⟨u, b, y, hy, t, op⟩ : ∃ u, C.behind p x u ∧ ∃ y, Ok y ∧ vals y u.1 = (x.groups.map radix).map (Aff.val e) ∧ ∀ g ∈ u.2, g.1.kind = .weight → W g.1 (vals y g.2) ≠ 0 := by
        obtain why | ⟨q, -, a, b, d⟩ := why
        · obtain ⟨q, a, b, y, hy, t, op⟩ := used _ _ _ (kind m ▸ why.2) (by rwa [World.weights, ← kind m])
          obtain ⟨x', f, n⟩ := (Option.any_eq_true ..).1 (List.all_eq_true.1 uses' q a); obtain ⟨n, k'⟩ := of_decide_eq_true n
          obtain rfl := S.one x' (looked f) x m (by rw [← (each _ (looked f)).1.1.2, ← (each _ m).1.1.2, n, b, ← kind m])
          exact ⟨_, k' why.1, y, hy, t, fun g i k => by have := op g i; rwa [World.weights, ← k] at this⟩
        obtain ⟨y, hy, t⟩ := Entry.spanned a hl
        refine ⟨_, d, y, hy, t, List.forall_mem_map.2 fun u j _ z => o ?_⟩
        obtain ⟨s, s'⟩ := b u j; obtain ⟨a, j', b⟩ := List.mem_filterMap.1 j; obtain ⟨_, -, j'⟩ := List.mem_filterMap.1 j'
        split at b; swap; · cases b
        obtain ⟨⟨rfl, r, b'⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 b
        rw [show List.map _ (List.map radix x.groups) = _ from t.symm, ← affOf_vals, ← s', affOf_vals, ← s]; exact unit (small ..) (by simpa [Ex.val, show W _ _ = 0 from z] using (hold y hy).zero _ (rules.1 (picked j')))
      obtain ⟨b, z⟩ := of_decide_eq_true b; replace z := nilEx_ok S seat.1 pr (List.all_eq_true.1 z s j) hy
      rw [gates_val, early b (fun k => by cases k) hy] at z
      replace z := (prime'.dvd_or_dvd z).resolve_left fun d => by
        replace b := (of_decide_eq_true b).2.1; clear * - b op d prime' unit small; generalize u.2 = gs at *
        induction gs with
        | nil => exact prime'.not_dvd_one d
        | cons g gs ih => exact (prime'.dvd_or_dvd d).elim (fun d => op g (.head _) (b _ (.head _)) (unit (small ..) d)) fun d => ih (fun _ m => op _ (.tail _ m)) d fun _ m => b _ (.tail _ m)
      rw [← pr, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Ex.val_sub, Ex.val_leaf, t, Bridge.least, show Bridge.read _ _ ⟨.data, 0, ""⟩ (List.map _ (List.map radix x.groups)) = _ from read_at (y := C.cover x s.2.2) (List.find?_cons_of_pos (decide_eq_true rfl)) (List.forall_mem_singleton.2 (of_decide_eq_true (sp s j).2).2.2.1) he] at z
      symm; simpa [cover, sub_eq_zero] using z
    rw [Bridge.least, show U _ _ = _ from read_at (lays x m) fr he, entry, no, List.append_nil, sumT, List.map_map, comp_def, List.map_congr_left term]; refine .trans (congrArg _ ?_) (least_cast (p := p) (pr ▸ small x.n _))
    generalize x.spots = ts at c
    rcases ts with _ | ⟨t, _ | ⟨t', _ | _⟩⟩ <;> simp at c
    · simp [c, digit]
    rcases c with c | c <;> simp [c, digit]
  refine ⟨w, fun l n => (wrest l).resolve_right (n ·.1), seat.1, lines, fun y c e ⟨he, _⟩ => ?_, fun x m => ⟨(each x m).1.2.1, fun e he => ?_⟩⟩; swap
  · rw [← read_at (lays x m) (each x m).1.2.2 he]; exact agree _ x m (Nat.lt_succ_self _) _ (axes_iff.2 (by simp [entry, List.forall₂_map_right_iff, List.forall₂_same, radix_lt he]))
  cases y with
  | range a b lo hi => obtain ⟨z, c⟩ := of_decide_eq_true c; have := rest z c he; exact ⟨_, this.1, this.2, by simp [Line.said, Head.val]⟩
  | bit a b => have := rest (by simp) c he; exact ⟨0, le_rfl, le_rfl, by rcases show w [a.val e, b.val e] = 0 ∨ w [a.val e, b.val e] = 1 by omega with u | u <;> simp [Line.said, Lots.zero, Term.val, Head.val, one, u]⟩
  | masks ts => exact ⟨0, le_rfl, le_rfl, (nil_at S seat.1 (fun _ _ => rfl) (Ev.Defs.hold (D := []) fun _ m => absurd m List.not_mem_nil) c he).trans Int.cast_zero.symm⟩
end KL.Lots.Site
