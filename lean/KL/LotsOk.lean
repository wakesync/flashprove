-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LotsOk.lean: a layout that passes holds all tensors in the format whose masks meet its demands. -/
import KL.LotsWord
set_option linter.unusedSectionVars false
namespace KL.Lots
open Finset Function _root_.KL.Even Spec Bridge
variable {p : ℕ} [Big p] {H : Plan} {W : World} {e : Env} {w v : List ℕ → ℤ}
local notation "σ" w => fun (_ : ℕ) l => ((w l : ℤ) : ZMod p)
attribute [local irreducible] thrice Eqn.even Marks.nil
theorem normal_iff {q : Said} : Keeps w p (normal p q) ↔ Keeps w p q := by
  unfold Keeps normal; refine (Eqn.even_iff Defs.hold_empty).trans (.trans ?_ (thrice_iff Defs.hold_empty))
  cases h : Eqn.cut _ _; exacts [.rfl, Eqn.cut_iff h]
theorem spelled_low : ∀ {ds : List Aff} {u}, u ∈ (spelled ds).vars → ∃ d ∈ ds, u ∈ d.vars
  | d :: ds, u, h => by
    rw [spelled, List.foldr_cons, Aff.add, Aff.vars, List.map_append, List.mem_append] at h
    exact h.elim (⟨d, .head _, ·⟩) fun h => let ⟨x, a, b⟩ := spelled_low (ds := ds) (u := u) (by simpa [Aff.scale, Aff.vars, spelled] using h); ⟨x, .tail _ a, b⟩
/-- A term is its entry times its cover. -/
theorem spot_val {shape i} (c : H.spotted p shape i) (seat : H.M.Seat W w) (tiles : ∀ R ∈ H.regions.toList, (R.fits H.M H.P.W ∧ (R.demand H.M).Met W) ∧ R.Labelled H.M W w ∧ R.Gathers H.M W w v H.P.W) {val : List ℕ → ℤ}
    (put : ∀ e, Ok e → let s := H.plot (H.spot i.t); prodF (σ H.P.r.entry) 0 s.fs e ≠ 0 → let l := [s.a.val e, s.b.val e]; v l = val (i.head.map (Aff.val e)) ∧ (List.Forall₂ (· ≤ ·) l shape → w l = v l)) (he : Ok e) :
    i.t.val (σ w) 0 e = i.t.coef * val (i.head.map (Aff.val e)) * (H.covering (H.spot i.t)).val (σ w) 0 e := by
  simp only [Plan.spotted, decide_eq_true_eq] at c; obtain ⟨z, ties, out, c⟩ := c
  obtain ⟨_, -, z⟩ := List.any_eq_true.1 z; obtain ⟨_, cut, z⟩ := (Option.any_eq_true ..).1 z
  replace z := Marks.nil_low seat.1 z he
  rw [show [i.t, _] = i.t :: List.map Term.neg [_] from rfl, sumT_cons, sumT_neg, sumT_cons, sumT_nil, add_zero, add_neg_eq_zero, re_var cut] at z; rw [z]; clear cut
  generalize H.spot i.t = s at *
  have at' {x : ZMod p} (y) (u : ∀ v ∉ s.bound, y v = e v) (k : prodF (σ H.P.r.entry) 0 s.ties y ≠ 0 → x = val (i.head.map (Aff.val y))) : prodF (σ w) 0 (s.ties ++ s.masks) y * x = val (i.head.map (Aff.val e)) * prodF (σ w) 0 (s.ties ++ s.masks) y := by
    by_cases o : prodF (σ w) 0 s.ties y = 0; · simp [o]
    rw [k (by rwa [ties_val ties _ (σ w)]), mul_comm, List.map_congr_left fun h m => Aff.congr h fun v j => u v (out h m v j)]
  unfold Plan.term Plan.covering Plan.plot at *
  cases h : H.tiled s with
  | none =>
    simp only [h, Term.val, Int.cast_one, one_mul, mul_assoc, ← sumOver_mul, decide_eq_true_eq] at c put ⊢
    refine sumOver_congr _ he fun y hy u => congrArg _ ?_
    obtain _ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩ := c
    rw [prodF_append, ← at' y u fun o => congrArg _ (((put y hy o).2 (.cons ((Aff.val_le hy _).trans a) (.cons ((Aff.val_le hy _).trans b) .nil))).trans (put y hy o).1)]; simp
  | some q =>
    obtain ⟨R, x, n, ds⟩ := q
    simp only [h, Term.val, Int.cast_one, one_mul, mul_assoc, ← sumOver_mul, decide_eq_true_eq, sumOver_append, prodF_append_fun (s.ties ++ s.masks), List.cons_append, varsOf_cons, List.forall_mem_append, List.forall_mem_flatMap] at c put ⊢
    simp only [Plan.tiled, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨j, _⟩, -, _, m, _, k, rfl, rfl, rfl⟩ := h; obtain ⟨⟨f, met⟩, l, g⟩ := tiles _ (Array.mem_toList_iff.2 (Array.mem_of_getElem? m))
    refine sumOver_congr _ he fun y hy u => ?_
    have left (bs : List Var) (high : ∀ v ∈ bs, 2 ^ 55 ≤ v.name) (f) := sumOver_mul_left bs (prodF (σ w) 0 (s.ties ++ s.masks)) f y fun y' o => prodF_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun v m => o v fun k => (high v k).not_gt (c.2.2 v m)
    rw [sumOver_mul, sumOver_mul, sumOver_mul, left _ (by simp [Region.row, Region.along, Region.deal, fresh]), left _ fun v m => le_trans (by omega) (Piece.vars_high v m), Region.read_ok f met l g k c.1 c.2.1 hy,
      Piece.live_sum seat (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true f).2 _ (List.mem_of_getElem? k))).2.2 (fun v m => let ⟨d, a, b⟩ := spelled_low m; (c.2.1 d (.tail _ (.tail _ a)) v b).trans (by omega)) hy,
      ← mul_assoc (val _ : ZMod p), ← at' y u fun o => congrArg _ (put y hy o).1]
    simp only [Aff.val_add, Aff.val_scale, val_num]; ring
/-- **All tensors in the format whose masks meet the demands**, with zeros where their gates are shut. -/
theorem lots_ok {shape laid zeros once uses free A} (pr : (p : ℤ) = prime) (c : faults H p shape laid zeros once uses free A = []) (small : ∀ n l, 2 * |W n l| < prime) (hold : once.Hold W) (law : A.Hold W)
    (met : ∀ d ∈ H.demands, d.Met W) (used : Used uses free W.weights) :
    ∃ w : List ℕ → ZMod p, clip shape w = w ∧ Tidy (neat laid) w ∧ Agree (proper laid) (tensors .weight laid w) W.weights ∧ ∀ e, Ok e → ∀ a ∈ zeros, w (a.map (Aff.val e)) = 0 := by
  simp only [faults, List.append_eq_nil_iff, par_eq, List.flatten_eq_nil_iff, List.flatMap_eq_nil_iff, List.forall_mem_map, need_nil, decide_eq_true_eq] at c
  generalize hi : H.items p laid once = items at c
  generalize namesOf _ = N, hE : laid ++ _ = E at c
  generalize hs : spanned _ _ _ = span, hn : nilEx _ _ _ _ = nil' at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨apart, pos, len, wide, row, none⟩, zero⟩, marks, ones⟩, pages, labels⟩, regions⟩, tidy⟩, places⟩, each⟩ := c
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 len
  have item {i} (m : i ∈ items) : (i.x ∈ freed (proper laid) ∧ i.s = H.plot (H.spot i.t)) ∧ ∀ r ∈ i.range, ∀ l, List.Forall₂ (· ≤ ·) l (tops i.x.axes) → r.1 ≤ W i.x.n l ∧ W i.x.n l ≤ r.2 := by
    simp only [← hi, Plan.items, par_eq, Plan.itemsOf, List.mem_flatten, List.mem_map, List.mem_filter, exists_exists_and_eq_and] at m
    obtain ⟨x, m, _, -, rfl⟩ := m
    refine ⟨⟨m.1, rfl⟩, fun r k l hl => ?_⟩
    obtain ⟨q, j, rfl⟩ := Option.map_eq_some_iff.1 k; obtain ⟨n, s⟩ := of_decide_eq_true (List.find?_some j :)
    obtain ⟨e, he, rfl⟩ := Entry.spanned s hl; exact n ▸ (hold e he).within q (List.mem_of_find?_eq_some j)
  let val (i : Bridge.Item) (l : List ℕ) := if List.Forall₂ (· ≤ ·) l (tops i.x.axes) then digit i.two i.t.coef (W i.x.n l) else 0
  obtain ⟨w, v, put, ⟨tiles, paged⟩, vrest, wrest⟩ := Plan.word (p := p) (H := H) (W := W) (cs := items.map fun i => (i.s, i.head)) (fun k l => items[k]?.elim 0 (val · l)) apart none wide row
    (by rw [List.zipIdx_map]; exact List.forall_mem_map.2 fun q m => (places q m).1.1) (by rwa [List.length_map]) fun q m => by rw [List.length_map]; exact ⟨(regions q m).1, (regions q m).2.1⟩
  rw [List.length_map] at vrest wrest
  replace put {i k} (h : items[k]? = some i) (e he z) := put ((i.s, i.head), k) (List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_map, h]; rfl)) e he z
  have spot {i k} (h : items[k]? = some i) := places (i, k) (List.mem_zipIdx_iff_getElem?.2 h)
  simp only [Std.HashSet.contains_ofList, List.contains_iff_mem, Option.any_eq_true, decide_eq_true_eq, List.getElem?_toArray, List.any_eq_true] at marks ones
  have sits (g) (m : g ∈ H.M.all.toList) (j) (hj : j ≤ g.top) : w [g.c + j, H.M.row] = W g.n [j] := by
    obtain ⟨-, -, i, k, ⟨n, t, two, flat, ties, r⟩, form⟩ := marks g m
    obtain ⟨e, he, x, y⟩ : ∃ e, Ok e ∧ i.head.map (Aff.val e) = [j] ∧ (H.spot i.t).a.val e = g.c + j := by
      obtain ⟨z, h, s⟩ | ⟨u, -, h, z, s⟩ := form; swap; · exact ⟨_, ok_zero.update (v := u) (z ▸ hj), by simp [h], by simp [s]⟩
      obtain ⟨y, h, o⟩ := List.map_eq_singleton_iff.1 h; have := y.val_le ok_zero
      exact ⟨_, ok_zero, by rw [h, List.map_singleton]; congr 1; omega, by rw [s, val_num]; omega⟩
    have u := put k e he; have s := (of_decide_eq_true (spot k).1.2).2.2.2
    simp only [(item (List.mem_of_getElem? k)).1.2, Plan.plot, Plan.tiled, flat, Option.bind_none, ties, r, x, y, k, val_num, decide_eq_true_eq] at u s
    obtain _ | ⟨s, -⟩ := s; replace u := u (by simp)
    simpa [val, t, hj, two, digit, n] using (u.2 (.cons (y ▸ (Aff.val_le he _).trans s) (.cons row .nil))).trans u.1
  have found {x g} (h : H.M.find x = some g) : g ∈ H.M.all.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? (Option.filter_eq_some_iff.1 h).1)
  have seat : H.M.Seat W w := ⟨⟨fun g m => ⟨(law.1 _ (marks g m).1).imp fun k h j hj => (sits g m j hj).trans (h j hj), fun c k o => by
      obtain ⟨g', f, rfl, n⟩ := (marks g m).2.1 c k; exact (sits g' (found f) 0 (by omega)).trans (law.2.2 _ n ((sits g m 0 (by omega)).symm.trans o))⟩,
    fun c k => by obtain ⟨g, f, rfl, n⟩ := ones c k; exact (sits g (found f) 0 (by omega)).trans (law.2.1 _ n)⟩, sits⟩
  have region {R} (m : R ∈ H.regions.toList) := regions (R, _) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_of_mem m).choose_spec)
  simp only [Plan.demands, List.forall_mem_append, List.forall_mem_map] at met
  have spans {k r} (s : span k r) : k < items.length + H.labels.length ∧ ∀ l, H.P.Owns (k + 2) l → r.1 ≤ v l ∧ v l ≤ r.2 := by
    subst hs; simp only [spanned, List.size_toArray, Std.HashSet.contains_ofList, List.contains_iff_mem, Option.any_eq_true, decide_eq_true_eq, List.getElem?_toArray, List.mem_map] at s
    have got {i} (hk : items[k]? = some i) (z : r.1 ≤ 0 ∧ 0 ≤ r.2) (h : ∀ y, List.Forall₂ (· ≤ ·) y (tops i.x.axes) → r.1 ≤ digit i.two i.t.coef (W i.x.n y) ∧ digit i.two i.t.coef (W i.x.n y) ≤ r.2) : k < items.length + H.labels.length ∧ ∀ l, H.P.Owns (k + 2) l → r.1 ≤ v l ∧ v l ≤ r.2 := by
      have lt := (List.getElem?_eq_some_iff.1 hk).1
      refine ⟨by omega, fun l o => (vrest l).elim (· ▸ z) fun ⟨k', o', u⟩ => ?_⟩
      obtain rfl : k = k' := Nat.add_right_cancel (Estates.Owns.one apart o o')
      obtain ⟨y, u⟩ := (if_pos lt ▸ u :); rw [u, hk, Option.elim]; unfold val; split_ifs with j; exacts [h y j, z]
    obtain ⟨i, hk, s⟩ | ⟨z, ⟨g, m, rfl⟩ | s⟩ := s
    · obtain ⟨z, s⟩ := of_decide_eq_true s; refine got hk z fun y u => ?_
      split_ifs at s with t; · simp only [digit, t, if_true]; omega
      obtain ⟨r, hr, s⟩ := (Option.any_eq_true ..).1 s; have := (item (List.mem_of_getElem? hk)).2 r hr y u; replace s := of_decide_eq_true s
      unfold digit at s ⊢; split_ifs at s ⊢ <;> first | omega | exact absurd ⟨‹_›, ‹_›⟩ t
    · obtain ⟨run, -, i, k, ⟨n, t, two, -⟩, -⟩ := marks g m; refine got k (by omega) fun y u => ?_
      rw [t] at u; obtain _ | ⟨u, ⟨⟩⟩ := u; obtain ⟨_, h⟩ := law.1 _ run; rw [digit, if_neg two, n, h _ u]; split_ifs <;> omega
    refine ⟨s.2, fun l o => (vrest l).elim (by omega) fun ⟨k', o', u⟩ => ?_⟩
    rw [if_neg (by have := Estates.Owns.one apart o o'; omega)] at u; omega
  have rest l : w l = 0 ∨ ∃ k, H.P.Owns (k + 2) l ∧ ∀ q, span k q → q.1 ≤ w l ∧ w l ≤ q.2 := by
    obtain z | ⟨-, z | ⟨k, u, o⟩⟩ := wrest l; exacts [.inl z, z ▸ (vrest l).imp_right fun ⟨k, o, _⟩ => ⟨k, o, fun q s => (spans s).2 l o⟩, .inr ⟨k, o, fun q s => absurd (spans s).1 u.not_gt⟩]
  have fix l (o : H.P.Owns 0 l) : w l = H.P.r.entry l := let ⟨x, m, z, _⟩ := o; absurd z (none x m)
  have lines : ∀ q ∈ H.lines, Keeps w p q := by
    simp only [Plan.lines, List.forall_mem_append, List.forall_mem_flatMap]
    refine ⟨fun R m => ⟨Region.lines_ok seat (region m).1 (met.1 R m) (tiles R m).1, Region.marked_ok (region m).1 (tiles R m).1 (tiles R m).2 fun q k => ⟨((region m).2.2.2 q k).1, fun n j => ?_⟩⟩,
      fun G m => Pages.lines_ok seat (pages G m) (met.2 G m) (paged G m)⟩
    obtain ⟨x, u, s⟩ := (Option.any_eq_true ..).1 (((region m).2.2.2 q k).2 n j); refine ⟨x, u, fun c hc i h y hy => (spans s).2 _ ?_⟩
    simpa [Aff.val, fresh, shift] using Estates.owns (((ok_zero.update (v := fresh 7 0) (Nat.le_of_lt_succ hc)).update (v := fresh (R.span - 1) 1) (Nat.le_sub_one_of_lt h)).update (v := fresh (2 ^ x.bits - 1) 2) (Nat.le_sub_one_of_lt hy)) ((region m).2.2.1 x (List.mem_of_getElem? u))
  let U := Bridge.read E fun _ l => (w l : ZMod p)
  have def' {n q} (h : entryDef N E (· = wts) n = some q) := entryDef_holds (U := U) («σ» := fun _ l => (w l : ZMod p)) (i := 0) h rfl fun j k => plus_low (of_decide_eq_true k ▸ by decide)
  have reads {n q} (h : entryDef N E (· = wts) n = some q) (e) (he : Ok e) : U n (q.2.head.map (Aff.val e)) = sumT (fun _ l => (w l : ZMod p)) e q.2.terms 0 := by
    have := def' h e; simp only [entryDef, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨j, a, x, -, ⟨-, -, d⟩, rfl⟩ := h
    exact ((congrFun (plus_id a) _).symm.trans (this ⟨he, nofun⟩)).trans (sumT_congr _ (fun i m => plus_low (of_decide_eq_true (List.all_eq_true.1 d i m) ▸ by decide)) (fun _ _ => rfl) fun _ _ _ _ => rfl)
  have nil {a} (h : nil' a) (e) (he : Ok e) : prime ∣ a.val (Bridge.least U) e := by
    subst hn; obtain ⟨ts, k, h⟩ := (Option.any_eq_true ..).1 h
    have := Marks.nil_ok seat.1 (Defs.hold_empty.addAll fun q m => let ⟨_, _, m⟩ := List.mem_map.1 (List.reduceOption_mem_iff.1 m); def' m) h he
    rwa [lower_val _ e k, sumT_nil, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, pr] at this
  have kind {x} (m : x ∈ freed (proper laid)) : x.n = ⟨.weight, x.n.layer, x.n.key⟩ := by rw [← (of_decide_eq_true (List.mem_filter.1 m).2).1]
  have own {x} (m : x ∈ freed (proper laid)) : tensors .weight laid (fun l => (w l : ZMod p)) x.n.layer x.n.key = Bridge.least U x.n ∧ ∀ Q : List ℕ → Prop,
      (∀ e, Ok e → U x.n ((x.opened p).head.map (Aff.val e)) = sumT (fun _ l => (w l : ZMod p)) e (x.opened p).terms 0 → Q ((x.opened p).head.map (Aff.val e))) → ∀ l, List.Forall₂ (· ≤ ·) l (tops x.axes) → Q l := by
    obtain ⟨f, d, -⟩ := each x m; obtain ⟨y, f, g⟩ := (Option.any_eq_true ..).1 f; obtain ⟨g, g'⟩ := of_decide_eq_true g; obtain ⟨q, d⟩ := Option.isSome_iff_exists.1 d
    have f' : E.find? (·.n = x.n) = y := by rw [← hE, List.find?_append, f]; rfl
    refine ⟨funext fun l => by simp only [tensors, Bridge.least, U, Bridge.read, ← kind m, f, f'], fun Q h l hl => ?_⟩
    have r := reads d; simp only [entryDef, f', Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, exists_eq_left', g, g'] at d
    obtain ⟨j, -, ⟨n, -⟩, rfl⟩ := d; obtain ⟨e, he, rfl⟩ := exists_groups (axes_iff.1 hl) n
    exact (thrice_iff («σ» := 0) Defs.hold_empty (q := ⟨.none, _, x.body⟩) (Q := fun h _ => Q h)).1 (fun e he => h e he.1
      ((thrice_iff Defs.hold_empty (q := ⟨.none, _, x.body⟩) (Q := (U x.n · = ·))).2 (fun e he => r e he.1) e he)) e ⟨he, nofun⟩
  have unit {n : ℤ} (s : 2 * |n| < prime) (d : prime ∣ n) : n = 0 := Int.eq_zero_of_abs_lt_dvd d (by omega)
  have prime' : Prime prime := pr ▸ Nat.prime_iff_prime_int.1 Big.prime
  have agree (r) : ∀ x ∈ freed (proper laid), H.rank x.n < r → ∀ l, List.Forall₂ (· ≤ ·) l (tops x.axes) → Bridge.least U x.n l = W x.n l := by
    induction r with | zero => nofun | succ r ih => ?_
    intro x m hr l hl
    have early {y : Ex} (c : earlier H (freed (proper laid)).toArray N x.n y) {e} (he : Ok e) : y.val (Bridge.least U) e = y.val W e := have c := of_decide_eq_true c
      val_inside (fun z k => ih z (let ⟨_, _, k⟩ := List.mem_filterMap.1 k; List.mem_of_getElem? (List.getElem?_toArray ▸ k)) (by have := c.2.2 z k; omega)) y c.1 c.2.1 he
    have shut {y : List Ix → Ex} {l} (hl : List.Forall₂ (· ≤ ·) l (tops x.axes)) (n : W x.n l ≠ 0) (c : behind (absorbers once) uses free (earlier H (freed (proper laid)).toArray N) nil' x y) : ∃ u e, Ok e ∧ vals e u = l ∧ prime ∣ (y u).val (Bridge.least U) e := by
      replace c := of_decide_eq_true c
      obtain ⟨u, j, e, he, t, o⟩ : ∃ u ∈ reasons (absorbers once) uses x, ∃ e, Ok e ∧ vals e u.1 = l ∧ u.2.Open W.weights e := by
        unfold reasons; split; swap
        · rename_i a; obtain ⟨q, a, b, r⟩ := used _ _ l (fun f => by obtain ⟨q, i, j⟩ := List.any_eq_true.1 (c.1 (kind m ▸ f)); exact List.find?_eq_none.1 a q i j) (by rwa [World.weights, ← kind m])
          exact ⟨q.2, List.mem_map_of_mem (List.mem_filter.2 ⟨a, decide_eq_true (b.trans (kind m).symm)⟩), r⟩
        rename_i q a; obtain ⟨e, he, t⟩ := Entry.spanned (of_decide_eq_true (List.find?_some a :)).2 hl
        refine ⟨_, .head _, e, he, t, List.forall_mem_map.2 fun u j z => n ?_⟩
        obtain ⟨j, s⟩ := List.mem_filter.1 j; obtain ⟨s, s'⟩ := of_decide_eq_true s; obtain ⟨y, j', b⟩ := List.mem_filterMap.1 j
        split at b; swap; · cases b
        obtain ⟨⟨rfl, r, b'⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 b
        rw [World.weights, ← b'] at z
        rw [← t, ← affOf_vals, ← s', affOf_vals, ← s]; exact unit (small ..) (by simpa [Ex.val, z] using (hold e he).zero _ j')
      obtain ⟨c, z⟩ := c.2 u j; replace z := nil z e he
      refine ⟨_, e, he, t, ?_⟩; generalize u.2 = gs at o z c
      induction gs with
      | nil => exact z
      | cons g gs ih => exact ih (fun _ m => o _ (.tail _ m)) ((prime'.dvd_or_dvd z).resolve_left fun y => o g (.head _) (by
          rw [early (c g (.head _)) he] at y; rw [World.weights, ← (of_decide_eq_true (c g (.head _))).2.1 g.1 (.head _)]; exact unit (small ..) y)) fun _ m => c _ (.tail _ m)
    have c := (each x m).2.2
    cases k : H.made x.n <;> simp only [k, Option.any_eq_true, decide_eq_true_eq, List.getElem?_toArray] at c; swap
    · obtain ⟨y, j, z, c⟩ := c; split at c; swap; · cases c
      obtain ⟨rfl, s, i⟩ := of_decide_eq_true c; obtain ⟨e, he, rfl⟩ := Entry.spanned s hl
      have := dvd_sub (nil z e he) ((hold e he).zero _ (List.mem_of_getElem? j)); simp only [Ex.val, early i he, add_sub_add_right_eq_sub] at this
      exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd this (by have := small x.n (vals e ‹_›); have := least_small pr (U x.n (vals e ‹_›)); unfold Bridge.least; grind))
    refine (own m).2 (fun l => List.Forall₂ (· ≤ ·) l (tops x.axes) → Bridge.least U x.n l = W x.n l) (fun e he h hl => ?_) l hl hl
    obtain c | ⟨c, c'⟩ := c; swap
    · rw [Bridge.least, h, c, sumT_nil, ZMod.valMinAbs_zero]; by_contra n
      obtain ⟨_, _, -, -, z⟩ := shut (y := fun _ => 1) hl (Ne.symm n) c'; exact prime'.not_dvd_one z
    have term (t) (j : t ∈ (x.opened p).terms) : t.val (fun _ l => (w l : ZMod p)) 0 e = (t.coef * digit ((x.opened p).terms.length = 2) t.coef (W x.n ((x.opened p).head.map (Aff.val e))) : ℤ) := by
      obtain ⟨r, i⟩ : ∃ r, ⟨x, (x.opened p).head, t, H.plot (H.spot t), (x.opened p).terms.length = 2, r⟩ ∈ items := ⟨_, by
        rw [← hi, Plan.items, par_eq]; exact List.mem_flatten.2 ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true k⟩), List.mem_map_of_mem j⟩⟩
      obtain ⟨n, hn⟩ := List.getElem?_of_mem i
      rw [spot_val (val := val _) (spot hn).1.2 seat (fun R m => ⟨⟨(region m).1, met.1 R m⟩, tiles R m⟩) (fun y hy z => by have := put hn y hy z; rwa [hn] at this) he, Int.cast_mul]; simp only [val, if_pos hl]
      by_cases o : W x.n ((x.opened p).head.map (Aff.val e)) = 0; · simp [o, digit]
      have c := (spot hn).2; refine (congrArg _ ?_).trans (mul_one _); split_ifs at c with g; swap
      · simpa [Term.val, add_neg_eq_zero] using Marks.nil_low seat.1 c he
      obtain ⟨d, c⟩ := of_decide_eq_true c; obtain ⟨d, hd, h⟩ := (Option.any_eq_true ..).1 d; obtain ⟨h, t⟩ := of_decide_eq_true h
      obtain ⟨u, y, -, s, z⟩ := shut hl o c
      rw [← pr, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Ex.val_sub, Ex.val_leaf, s, Bridge.least, show (x.opened p).head.map (Aff.val e) = d.2.head.map (Aff.val e) by
        simpa [comp_def, tidyA_val] using congrArg (List.map (Aff.val e)) h.symm, reads hd e he, t] at z
      symm; simpa [Plan.cover, sub_eq_zero] using z
    rw [Bridge.least, h, sumT, List.map_congr_left term]; refine .trans (congrArg _ ?_) (least_cast (p := p) (pr ▸ small x.n _))
    generalize (x.opened p).terms = ts at c
    rcases ts with _ | ⟨t, _ | ⟨t', _ | _⟩⟩ <;> simp at c
    · simp [c, digit]
    rcases c with c | c <;> simp [c, digit]
  refine ⟨fun l => w l, funext fun l => ite_eq_left_iff.2 fun n => by simp only [(wrest l).resolve_right (n ·.1), Int.cast_zero], fun q m e he => ?_, fun x m l hl => by rw [(own m).1, World.weights, ← kind m]; exact agree _ x m (Nat.lt_succ_self _) l hl,
    fun e he x m => by_contra fun n => ?_⟩
  · have at' : At 0 q.1.cond e := ⟨he, by obtain ⟨_, -, k⟩ := List.mem_filterMap.1 m; obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; nofun⟩
    obtain c | ⟨z, c⟩ | ⟨-, c⟩ | c := tidy q m; rotate_left
    · exact ⟨0, by simp [z], by simp [z], by simpa using Marks.nil_low seat.1 c he⟩
    · simp only [lone, decide_eq_true_eq, Option.any_eq_true, Option.bind_eq_some_iff, List.getElem?_toArray] at c
      obtain ⟨z, i, ⟨_, -, _, -, k⟩, s, r, u, c⟩ := c; have j := item (List.mem_of_getElem? k)
      refine (thrice_iff Defs.hold_empty (q := q.1) (Q := fun _ (s : ZMod p) => ∃ n : ℤ, q.2.1 ≤ n ∧ n ≤ q.2.2 ∧ s = n)).1 (fun e _ => (own j.1.1).2 (fun l => List.Forall₂ (· ≤ ·) l (tops i.x.axes) → _) (fun y _ h hl => ?_) _ (List.forall₂_refl _) (List.forall₂_refl _)) e at'
      have := j.2 r u _ hl; refine ⟨_, c.1.trans this.1, this.2.trans c.2, ?_⟩
      rw [← agree _ _ j.1.1 (Nat.lt_succ_self _) _ hl, Bridge.least, ZMod.coe_valMinAbs, h, s]; exact sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun t a v b => by simp [z t a] at b
    · obtain ⟨y, j, u⟩ := List.mem_map.1 (List.mem_of_getElem? (List.getElem?_toArray ▸ c)); exact normal_iff.1 (u ▸ normal_iff.2 (lines y j)) e at'
    refine (thrice_iff Defs.hold_empty (q := q.1) (Q := fun _ (s : ZMod p) => ∃ n : ℤ, q.2.1 ≤ n ∧ n ≤ q.2.2 ∧ s = n)).1 (fun e he => ?_) e at'
    simp only [closed, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at c
    rcases c with (c | c) | ⟨t, -, z, o, c⟩
    exacts [Estates.still_ok fix he.1 c, Estates.ranged_ok apart fix (fun l _ => rest l) he.1 c, by
      obtain ⟨n, a, b, s⟩ := Estates.ranged_ok apart fix (fun l _ => rest l) he.1 c; simp [Term.val] at s
      exact ⟨0, by simp [z], by simp [z], by rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp [sumT_perm o, Term.val, s]⟩]
  obtain ⟨k, ⟨y, j, o, u⟩, -⟩ := (rest (x.map (Aff.val e))).resolve_left fun z => n (by simp [z])
  have := Nat.mul_le_mul_left H.P.W ((x.getD 1 (num 0)).val_le he); have := Nat.mul_le_mul_left H.P.W ((x.getD 1 (num 0)).c_le e); have := Nat.mod_lt ((x.map (Aff.val e)).getD 0 0) pos
  rw [show (x.map (Aff.val e)).getD 1 0 = _ from List.getD_map x (num 0) (Aff.val e)] at u; have := (x.getD 1 (num 0)).val_le he; have := (x.getD 1 (num 0)).c_le e
  rw [Estates.pos, if_neg (by have := (zero x m).1; omega)] at u; have := ((zero x m).2 y j).resolve_left (by omega); rw [Nat.mul_succ] at this; omega
end KL.Lots
