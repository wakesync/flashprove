-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeSame.lean: steps keep the entries, and lists that carry the proof. -/
import KL.TapeDen
namespace KL.Tape
open Classical
theorem mapM_forall₂ {α β : Type} {g : α → Option β} : ∀ {l us}, l.mapM g = some us → List.Forall₂ (g · = some ·) l us
  | [], _, h => by cases h; exact .nil
  | a :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, x, _, y, rfl⟩ := h; exact .cons x (mapM_forall₂ y)
variable {Z : Type} [CommRing Z] {φ : Ex → Z} {S : Alg} {room : Ix} {l : At} {p : Mono}
theorem inside_congr {w w' x y} (h : Fits w x ↔ Fits w' y) : (inside w x : Z) = inside w' y := if_congr h rfl rfl
theorem Mono.den_dead {o w} (h : ∀ r, Reach (lists p.fs) r → ¬Fits w (p.off.get + o + r)) : p.den φ o (inside w) = 0 :=
  (Mono.den_congr (g' := fun _ => 0) (o' := 0) fun r m => if_neg (h r m)).trans (by rw [Mono.den, den_zero, mul_zero])
theorem Fits.zero (hl : Fits room l) {a} (h : room.get a = 0) : l a = 0 := by have := hl a; omega
theorem Test.fits (a) {r} (h : Reach (lists p.fs) r) : ∃ k, ∀ x, let t := p.test room a; 0 ≤ p.off.get a + x + r a ∧ p.off.get a + x + r a ≤ t.top ↔ t.least (x + t.lo) ≤ k ∧ k ≤ t.most (x + t.lo) := by
  obtain ⟨b, c, d⟩ := p.reach_ok a h
  obtain ⟨k, e⟩ : (p.test room a).grain ∣ p.off.get a + r a - (p.reach a).1 := by
    simp only [Mono.test]; rcases le_total ((p.reach a).2.2 : ℤ) 1 with g | g; exacts [by simp [g], by simpa [g]]
  have pos : 0 < (p.test room a).grain := by simp [Mono.test]
  refine ⟨k, fun x => ?_⟩
  simp only [least, most]
  rw [Int.le_ediv_iff_mul_le pos, ← Int.lt_add_one_iff (b := k), Int.ediv_lt_iff_lt_mul pos, add_mul, mul_comm k, ← e]
  simp only [Mono.test]; omega
theorem fit_ok (hl : Fits room l) {r} (h : Reach (lists p.fs) r) : ∀ (axes : List ℕ) (i : Ix),
    Fits p.win (p.off.get + (-l + i.get) + r) ↔ ∃ j ∈ fit (axes.map (p.test room)) i, Fits p.win (p.off.get + (-l + j.get) + r)
  | [], _ => by simp [fit]
  | a :: axes, i => by
    obtain ⟨k, e⟩ := Test.fits (room := room) a h
    have ta : (p.test room a).a = a := rfl
    have tt : (p.test room a).top = p.win.get a + room.get a := rfl
    simp only [List.map_cons, fit, ta] at e ⊢
    split
    · refine iff_of_false (fun f => ?_) (by simp)
      have := f a; have := hl a; have := (e (i.get a)).1 (by simp at *; omega); omega
    split; swap; exact fit_ok hl h ..
    generalize (if _ ≤ (p.test room a).span then max _ _ else _ : ℤ) = v
    rw [← fit_ok hl h]; split; swap; rfl
    rename_i fr c
    have z : room.get a = 0 := (of_decide_eq_true fr).1
    refine forall_congr' fun b => ?_
    by_cases g : b = a; swap; simp [g]
    have x := e (i.get a); have y := e (v - (p.test room a).lo)
    rw [sub_add_cancel, c.1, c.2, ← x] at y
    simp [g, hl.zero z]; omega
theorem fits_ok (hl : Fits room l) {r} (h : Reach (lists p.fs) r) (axes : List ℕ) (x y : Ix) : let ts := axes.map (p.test room)
    Fits p.win (p.off.get + (-l + (x.add 1 y).get) + r) ↔ ∃ j ∈ fits ts (walls ts x) x y, Fits p.win (p.off.get + (-l + j.get) + r) := by
  unfold fits; intro ts; split; exact fit_ok hl h ..
  refine iff_of_false (fun f => ‹¬_› ?_) (by simp)
  simp only [walls, ts, List.all_eq_true, List.forall_mem_map, Bool.and_eq_true, decide_eq_true_eq, Mono.test]
  intro a _; have := f a; have := hl a; have := p.reach_ok a h; simp [Ix.add_get] at *; omega
theorem weigh_pairs (h : Hom S φ) (hl : Fits room l) (axes : List ℕ) (e) : ∀ gs out, let D x := p.den φ (-l + x) (inside p.win)
    weigh φ (pairs S (axes.map (p.test room)) e gs out) D = weigh φ out D + φ e.2 * weigh φ gs (D <| e.1.get + ·)
  | [], _ => by simp [pairs]
  | g :: gs, out => by
    refine (weigh_pairs h hl axes e gs _).trans ?_
    have f r (m : Reach (lists p.fs) r) := fits_ok hl m axes e.1 g.1
    dsimp only at f; rw [Ix.add_get, one_smul] at f
    dsimp only; split <;> rename_i c <;> simp only [c, Option.mem_def, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, iff_false] at f
    · rw [weigh_cons, weigh_cons, h.prod, Mono.den_congr fun r m => inside_congr (f r m).symm]; ring
    · rw [weigh_cons, Mono.den_dead f]; ring
theorem weigh_bins {key : Ix → ℕ} {k G} : ∀ (gs : Entries) (b : Array Entries), k < b.size →
    weigh φ ((gs.foldl (fun b g => b.modify (key g.1) (g :: ·)) b).getD k []) G = weigh φ (gs.filter (key ·.1 = k)) G + weigh φ (b.getD k []) G
  | [], _, _ => by simp
  | g :: gs, b, h => by
    rw [List.foldl_cons, weigh_bins gs _ (by simpa), List.filter_cons]
    by_cases e : key g.1 = k <;> simp [e, h, Array.getElem_modify]; ring
theorem weigh_bin {key k G m} (gs) (h : k < m) : weigh φ ((bins key m gs).getD k []) G = weigh φ (gs.filter (key ·.1 = k)) G := (weigh_bins _ _ (by simpa)).trans (by simp [h])
theorem weigh_fold {F : Entries → Ix × Ex → Entries} {G H} : ∀ (es out : Entries), (∀ out, ∀ e ∈ es, weigh φ (F out e) G = weigh φ out G + φ e.2 * H e.1.get) → weigh φ (es.foldl F out) G = weigh φ out G + weigh φ es H
  | [], _, _ => by simp
  | e :: es, out, h => by rw [List.foldl_cons, weigh_fold es _ fun o x m => h o x (.tail _ m), h _ _ (.head _), weigh_cons, add_assoc]
theorem den_runAt (h : Hom S φ) {i n d q} (e : runAt i p = some (n, d, q)) : q.win = p.win ∧ ∀ o g, p.den φ o g = ∑ t ∈ Finset.range n, q.den φ (o + (t : ℤ) • d.get) g := by
  obtain ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 e
  split at b <;> cases b
  exact ⟨rfl, fun _ _ => by rw [Mono.den_pull a, ‹x.1.body = _›, weigh_run h]⟩
theorem Mono.den_sum (n) (o) (v : ℕ → At) (g) : ∑ t ∈ Finset.range n, p.den φ (o + v t) g = p.den φ o fun x => ∑ t ∈ Finset.range n, g (x + v t) := by
  simp only [den, ← Finset.mul_sum, ← add_assoc]; generalize p.off.get + o = o
  congr 1
  induction lists p.fs generalizing o with
  | nil => rfl
  | cons f fs ih => simp only [Tape.den, ← ih, add_right_comm o (v _)]; clear ih; induction f <;> simp [*, Finset.sum_add_distrib, Finset.mul_sum]
theorem one_run {w d : Ix} {j} {s : ℤ} (n : ℕ) (x : At) (hs : s * s = 1) (hd : s = -d.get j) (hw : w.get j = 0) :
    ∑ t ∈ Finset.range n, (inside w (x + (t : ℤ) • d.get) : Z) = if 0 ≤ s * x j ∧ s * x j < n then inside w (x + (s * x j) • d.get) else 0 := by
  have off (t : ℕ) (h : t ≠ s * x j) : (inside w (x + (t : ℤ) • d.get) : Z) = 0 := if_neg fun f => h (by
    have := f j; have : x j = t * s := by simp at this; nlinarith
    rw [this, mul_left_comm, hs, mul_one])
  split
  · rw [Finset.sum_eq_single_of_mem (s * x j).toNat (Finset.mem_range.2 (by omega)) fun t _ _ => off t (by omega), Int.toNat_of_nonneg (by omega)]
  · exact Finset.sum_eq_zero fun t m => off t (by have := Finset.mem_range.1 m; omega)
theorem run_grid (a b : ℕ) (d o : At) (D : At → Z) : ∑ t ∈ Finset.range (b * a), D (o + (t : ℤ) • d) = ∑ s ∈ Finset.range a, ∑ u ∈ Finset.range b, D (o + (s : ℤ) • d + (u : ℤ) • (0 + (a : ℤ) • d)) := by
  rw [sum_range_mul, Finset.sum_comm]; congr! 3; push_cast; module
/-- **A step keeps the entries.** -/
theorem Step.apply_ok (h : Hom S φ) (hl : Fits room l) {s : Step} {ps} (e : s.apply S room p = some ps) : worth φ l ps = p.val φ l := by
  cases s <;> simp only [apply, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at e
  case join i j keys axes =>
    obtain ⟨f, fs, a, gs, rest, b, rfl⟩ := e
    have b (o g) : Mono.den φ { p with fs } o g = weigh φ gs fun y => Mono.den φ { p with fs := rest } (o + y) g := by
      cases j with
      | none => cases b; simp [h.one]
      | some j => obtain ⟨_, c, ⟨⟩⟩ := Option.map_eq_some_iff.1 b; exact Mono.den_pull (p := { p with fs }) c
    simp only [worth, Mono.val, List.map_singleton, List.sum_singleton, Mono.times_win, Mono.den_times h, Mono.den_pull a, b, add_assoc]
    refine (weigh_collect h).trans ?_
    split <;> refine (weigh_fold _ _ fun out e _ => (weigh_pairs (p := { p with fs := rest }) h hl ..).trans ?_).trans (zero_add _); rfl
    congr 2
    generalize hk : List.map _ (keys.filter _) = ks
    refine (weigh_bin _ ?_).trans (weigh_filter _ fun g _ ne => ?_)
    · clear hk; induction ks using List.reverseRecOn; exacts [Nat.succ_pos _, List.foldl_append ▸ Nat.mod_lt _ (Nat.succ_pos _)]
    refine mul_eq_zero_of_right _ (Mono.den_dead fun r m f => ne (decide_eq_true (List.foldl_ext _ _ _ fun k q c => ?_)))
    obtain ⟨a, c', rfl⟩ := List.mem_map.1 (hk ▸ c)
    have c := of_decide_eq_true (List.mem_filter.1 c').2
    have := f a; have d := (Mono.reach_ok _ a m).2.2
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (b := g.1.get a - _) ?_)]
    simp [c, hl.zero c.2] at this; exact (dvd_neg.2 d).trans (dvd_of_eq (by dsimp only; omega))
  case solve i j via =>
    obtain ⟨n, d, q, a, ⟨s1, w, z⟩, e⟩ := e
    obtain ⟨a, b⟩ := den_runAt h a
    have lz := hl.zero z
    rw [Mono.val, b, Mono.den_sum]
    simp only [one_run n _ s1 rfl w]
    have sl (x : At) : sliding j (Ix.nil.add (-d.get j) d) x = x + (-d.get j * x j) • d.get := by ext; simp; ring
    split at e <;> cases e <;> simp only [worth, List.map_singleton, List.sum_singleton] <;> refine (q.den_slide h (by simp [lz])).trans (Mono.den_congr fun r m => ?_) <;>
      simp only [Mono.slide, Mono.moved_win, a, Function.comp]
    · rw [sl]; split; rfl
      rename_i c ne
      refine if_neg fun f => ne ?_
      rcases c with c | c
      · have := q.reach_ok j m; rcases mul_self_eq_one_iff.1 s1 with u | u <;> simp only [u, Pi.add_apply, Pi.neg_apply, lz] at c ⊢ <;> omega
      · obtain ⟨b, -, c⟩ := (Option.any_eq_true ..).1 c
        have c := of_decide_eq_true c
        have := q.reach_ok b m; have := f b; have := hl b
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, c.1] at *; omega
    · generalize q.off.get + -l + r = x
      rw [inside, inside, ← ite_and]
      refine if_congr ⟨fun f => ⟨?_, fun b => ?_⟩, fun f b => ?_⟩ rfl rfl
      · have := f j; simp at this ⊢; rcases mul_self_eq_one_iff.1 s1 with u | u <;> rw [neg_eq_iff_eq_neg] at u <;> simp [u] at this ⊢ <;> omega
      · by_cases g : b = j
        · rcases mul_self_eq_one_iff.1 s1 with u | u <;> rw [neg_eq_iff_eq_neg] at u <;> simp [u, g, w]
        · simpa [g, mul_assoc, mul_left_comm] using f b
      · by_cases g : b = j
        · have := f.1; rcases mul_self_eq_one_iff.1 s1 with u | u <;> rw [neg_eq_iff_eq_neg] at u <;> simp [u, g, w] at this ⊢ <;> omega
        · simpa [g, mul_assoc, mul_left_comm] using f.2 b
  case drop j =>
    obtain ⟨⟨z, c⟩, rfl⟩ := e
    have lz := hl.zero z
    simp only [worth, List.map_singleton, List.sum_singleton]
    refine (p.den_slide h (by simp [lz])).trans (Mono.den_congr fun r m => inside_congr (forall_congr' fun b => ?_))
    have := p.reach_ok j m
    by_cases g : b = j <;> simp [g, Mono.slide, Ix.slide, lz]; omega
  case divide j k n c lead =>
    obtain ⟨⟨ne, z, z', w, o, no, c⟩, rfl⟩ := e
    have no q (m : q ∈ p.fs) := Fac.level (f := q) (a := k) (by simpa using List.all_eq_true.1 no q m)
    simp only [worth, List.map_singleton, List.sum_singleton, Mono.val, Mono.moved_win]
    refine (Mono.den_congr (o' := -l) (g' := inside p.win ∘ sliding k ((Ix.one j n).add (-1) (.one k))) fun r m => inside_congr ?_).trans (p.den_moved (o := -l) (o' := -l) (g := inside p.win) h .id (sliding k ((Ix.one j n).add (-1) (.one k))) (fun q m e m' _ => by ext; simp [no q m e m'])
      (fun q m e m' x c u => ?_) ?_)
    rotate_right; · ext; simp [ne.symm, o, hl.zero z']; split_ifs <;> ring
    · have := Mono.reach_ok _ j m
      generalize hx : _ + -l + r = x
      have : p.win.get j - n < x j ∧ x j < n := by simp [← hx, hl.zero z]; omega
      have same (u : x k = 0) : sliding k ((Ix.one j n).add (-1) (.one k)) x = x := by ext; simp [u]
      refine ⟨fun f => by rwa [same (by have := f k; omega)], fun f => by rwa [same (by have := f j; simp [ne] at this; nlinarith)] at f⟩
    · have : c * x.get k = 0 := (congrFun u k).symm.trans (no q m e m')
      ext; simp [ne.symm, mul_add, this]; split_ifs <;> ring
  case digits i a =>
    obtain ⟨n, d, q, a, c, rfl⟩ := e
    obtain ⟨a, b⟩ := den_runAt h a
    simp only [worth, List.map_singleton, List.sum_singleton, Mono.val, Mono.times_win, Mono.den_times h, weigh_run h, a, b, Ix.add_get, Ix.get_nil]
    rw [← run_grid _ _ _ _ (q.den φ · _), Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero c)]
  case fuse i j =>
    obtain ⟨n, d, q, a, m, _, q', a', rfl, rfl⟩ := e
    obtain ⟨a, b⟩ := den_runAt h a; obtain ⟨a', b'⟩ := den_runAt h a'
    simp only [worth, List.map_singleton, List.sum_singleton, Mono.val, Mono.times_win, Mono.den_times h, weigh_run h, a, b, a', b', Ix.add_get, Ix.get_nil]
    exact run_grid _ _ _ _ (q'.den φ · _)
  case cut i a =>
    obtain ⟨n, d, q, a, c, rfl⟩ := e
    obtain ⟨a, b⟩ := den_runAt h a
    simp only [worth, List.map, List.sum_cons, List.sum_nil, Mono.val, Mono.times_win, Mono.den_times h, weigh_run h, b, Mono.den_off, add_zero]
    rw [← Nat.add_sub_cancel' c, Finset.sum_range_add, Nat.add_sub_cancel_left, a]; congr! 3; push_cast; module
  case vanish j =>
    obtain ⟨c, rfl⟩ := e
    refine (Mono.den_dead fun r m f => ?_).symm
    simpa [Option.isNone_iff_eq_none.1 c] using (fit_ok hl m [j] .nil).1 (by simpa)
  case sort le =>
    subst e
    simp [worth, Mono.val, Mono.den, h.prod, h.one, lists, den_perm ((List.mergeSort_perm p.fs le).map _)]
theorem nil_ok (h : Hom S φ) (e : p.scale.nil ∨ p.extra.nil) : p.val φ l = 0 := by rcases e with e | e <;> simp [Mono.val, Mono.den, h.nil e]
theorem den_same (h : Hom S φ) {g} : ∀ {fs gs : List Fac} {o}, fs.isEqv gs (·.body.same S ·.body) → den φ (lists fs) o g = den φ (lists gs) o g
  | [], [], _, _ => rfl
  | a :: fs, b :: gs, o, e => by
    rw [List.isEqv, Bool.and_eq_true] at e
    refine (weigh_congr (G' := fun x => den φ (lists gs) (o + x) g) fun x _ => den_same h e.2).trans ?_
    simp only [lists, List.map_cons, den]
    have c := e.1; unfold Body.same at c; split at c <;> simp_all only [decide_eq_true_eq, reduceCtorEq, Body.all]
    rename_i es gs _ _; clear * - c h
    induction es generalizing gs with
    | nil => cases gs; exacts [rfl, nomatch c]
    | cons x es ih => cases gs; cases c; simp only [List.isEqv, Bool.and_eq_true, decide_eq_true_eq] at c; rw [weigh_cons, weigh_cons, ih _ c.2, c.1.1, h.same _ _ c.1.2]
theorem gather_ok (h : Hom S φ) {k ps} (e : gather S k ps = some p) : p.val φ l = worth φ l ps := by
  unfold gather at e; split at e; cases e
  rename_i q qs
  simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, List.all_eq_true, decide_eq_true_eq] at e
  obtain ⟨a, es, b, rfl⟩ := e
  replace a : ∀ x ∈ q :: qs, x.win = q.win ∧ ∀ o g, den φ (lists (x.fs.drop (x.fs.length - k))) o g = den φ (lists (q.fs.drop (q.fs.length - k))) o g :=
    List.forall_mem_cons.2 ⟨⟨rfl, fun _ _ => rfl⟩, fun x m => ⟨(a x m).1, fun _ _ => den_same h (a x m).2⟩⟩
  rw [Mono.val, Mono.den_times h, Mono.times_win, Body.all, weigh_collect h]
  replace b := mapM_forall₂ b
  generalize q :: qs = all at a b
  induction b with
  | nil => rfl
  | @cons x _ _ _ c _ ih =>
    rw [List.flatten_cons, weigh_append, ih fun y m => a y (.tail _ m)]
    refine congrArg (· + _) ?_
    obtain ⟨a, a'⟩ := a x (.head _)
    simp only [Mono.val, Mono.den, h.one, ← a', a]
    conv_rhs => rw [← x.fs.take_append_drop (x.fs.length - k)]
    unfold Mono.head at c; dsimp only at c
    split at c <;> cases c <;> simp [*, h.prod, lists, den, weigh, Function.comp_def, Ix.add_get, ← List.sum_map_mul_left, mul_assoc, add_comm, add_left_comm, add_assoc]

@[noinline] def later {α β γ : Type} (join : α → β → γ) (x : Task α) (y : β) : γ := join x.get y
/-- Long lists go by halves to several threads. -/
def halves {α γ : Type} (f : List α → γ) (join : γ → γ → γ) (few : ℕ) : ℕ → List α → γ
  | 0, l => f l
  | d + 1, l => let k := l.length / 2; if k < few then f l else
      let x := Task.spawn (fun _ => halves f join few d (l.take k)) 2; later join x (halves f join few d (l.drop k))
theorem halves_eq {α γ : Type} {f : List α → γ} {join few} (h : ∀ a b, f (a ++ b) = join (f a) (f b)) : ∀ d l, halves f join few d l = f l
  | 0, _ => rfl
  | d + 1, l => by simp only [halves, later, halves_eq h d, Task.spawn, ← h, List.take_append_drop, ite_self]
def Same (S : Alg) (room : Ix) (ps : List Mono) := {qs : List Mono // ∀ {Z : Type} [CommRing Z] (φ : Ex → Z), Hom S φ → ∀ l, Fits room l → worth φ l qs = worth φ l ps}
namespace Same
variable {ps : List Mono}
def refl : Same S room ps := ⟨ps, fun _ _ _ _ => rfl⟩
@[inline] def copied (f : ∀ S, Option (Same S room ps)) : Option (Same S room ps) := (f S.copy).map fun x => ⟨x.1, fun φ h => x.2 φ (S.copy_eq.symm ▸ h)⟩
instance : Inhabited (Same S room ps) := ⟨refl⟩
@[inline] def trans (x : Same S room ps) (f : ∀ qs, Same S room qs) : Same S room ps := ⟨(f x.1).1, fun _ h _ hl => ((f _).2 _ h _ hl).trans (x.2 _ h _ hl)⟩
def step (s : Step) (p : Mono) : Option (Same S room [p]) := match e : s.apply S room p with
  | none => none | some qs => some ⟨qs, fun _ h _ hl => by simpa [worth] using Step.apply_ok h hl e⟩
theorem worth_append (a b) : worth φ l (a ++ b) = worth φ l a + worth φ l b := by simp [worth]
/-- Each product that isn't 0. -/
def each (f : ∀ p, Option (Same S room [p])) : ∀ ps, Option (Same S room ps)
  | [] => some refl
  | p :: ps => if e : p.scale.nil ∨ p.extra.nil then (each f ps).map fun y => ⟨y.1, fun _ h _ hl => by rw [y.2 _ h _ hl]; simp [worth, nil_ok h e]⟩
    else (f p).bind fun x => (each f ps).map fun y => ⟨x.1 ++ y.1, fun _ h _ hl => by rw [worth_append, x.2 _ h _ hl, y.2 _ h _ hl, ← worth_append]; rfl⟩
def abreast (f : ∀ p, Same S room [p]) : ∀ ps, Same S room ps
  | [] => refl
  | p :: ps => let x := Task.spawn fun _ => f p; let y := abreast f ps; ⟨x.get.1 ++ y.1, fun _ h _ hl => by rw [worth_append, x.get.2 _ h _ hl, y.2 _ h _ hl, ← worth_append]; rfl⟩
@[inline] def bind (x : Same S room ps) (f : ∀ p, Option (Same S room [p])) : Option (Same S room ps) := (each f x.1).map fun y => ⟨y.1, fun _ h _ hl => (y.2 _ h _ hl).trans (x.2 _ h _ hl)⟩
/-- Products with one key become one, if they share so many factors. -/
def group (key : Mono → ℕ × ℕ) (ps : List Mono) : Same S room ps :=
  ⟨(((ps.map fun p => (key p, p)).mergeSort (·.1.1 ≤ ·.1.1)).splitBy (·.1.1 = ·.1.1)).flatMap fun g => let l := g.map (·.2)
    if g.length = 1 then l else ((gather S (g.headD default).1.2 l).map ([·])).getD l, fun φ h l _ => by
      have a := ((List.mergeSort_perm (ps.map fun p => (key p, p)) (·.1.1 ≤ ·.1.1)).map (·.2.val φ l)).sum_eq
      rw [List.map_map] at a
      refine .trans ?_ a
      generalize List.mergeSort _ _ = sorted
      conv_rhs => rw [← List.flatten_splitBy (·.1.1 = ·.1.1) sorted]
      generalize List.splitBy _ _ = gs
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        rw [List.flatMap_cons, worth_append, ih, List.flatten_cons, List.map_append, List.sum_append]
        refine congrArg (· + _) (.trans ?_ (congrArg List.sum List.map_map : worth φ l (g.map (·.2)) = _))
        dsimp only; split; rfl
        cases e : gather S _ _; exacts [rfl, by simpa [worth] using gather_ok h e]⟩
def groupAbreast (key : Mono → ℕ × ℕ) (ps : List Mono) : Same S room ps :=
  ⟨halves (fun gs => let S := S.copy; gs.flatMap fun g => let l := g.map (·.2); if g.length = 1 then l else ((gather S (g.headD default).1.2 l).map ([·])).getD l) (· ++ ·) 8 6
    (((halves (·.map fun p => (key p, p)) (· ++ ·) 8 6 ps).mergeSort (·.1.1 ≤ ·.1.1)).splitBy (·.1.1 = ·.1.1)), by
      rw [halves_eq fun _ _ => List.flatMap_append, halves_eq fun _ _ => List.map_append, S.copy_eq]; exact (group key ps).2⟩
@[csimp] theorem group_eq : @group = @groupAbreast := by
  funext; apply Subtype.ext; rw [groupAbreast, group]; dsimp only; rw [halves_eq fun _ _ => List.flatMap_append, halves_eq fun _ _ => List.map_append, Alg.copy_eq]
end Same
end KL.Tape
