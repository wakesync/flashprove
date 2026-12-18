-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeDen.lean: the entries of a product. -/
import KL.TapePoly
namespace KL.Tape
open Classical
variable {Z : Type} [CommRing Z]
/-- Values for expressions. -/
structure Hom (S : Alg) (φ : Ex → Z) : Prop where
  zero : φ (.const 0) = 0
  one : φ (.const 1) = 1
  int : ∀ n, φ (S.int n) = n
  prod : ∀ x y, φ (x.prod S y) = φ x * φ y
  sum : ∀ x y, φ (x.sum S y) = φ x + φ y
  less : ∀ x y, φ (x.less S y) = φ x - φ y
  same : ∀ x y, S.same x y → φ x = φ y
abbrev At := ℕ → ℤ
variable (φ : Ex → Z)
def weigh (es : Entries) (G : At → Z) : Z := (es.map fun e => φ e.2 * G e.1.get).sum
def den : List Entries → At → (At → Z) → Z
  | [], o, g => g o
  | f :: fs, o, g => weigh φ f fun x => den fs (o + x) g
def Fits (room : Ix) (l : At) : Prop := ∀ a, 0 ≤ l a ∧ l a ≤ room.get a
noncomputable def inside (win : Ix) (x : At) : Z := if Fits win x then 1 else 0
def lists (fs : List Fac) : List Entries := fs.map (·.body.all)
def Mono.den (p : Mono) (o : At) (g : At → Z) : Z := φ p.scale * φ p.extra * Tape.den φ (lists p.fs) (p.off.get + o) g
noncomputable def Mono.val (l : At) (p : Mono) : Z := p.den φ (-l) (inside p.win)
noncomputable def worth (l : At) (ps : List Mono) : Z := (ps.map (·.val φ l)).sum
variable {φ} {S : Alg} {G G' : At → Z} {es gs : Entries} {o o' : At} {g g' : At → Z}

@[simp] theorem Ix.get_nil : Ix.nil.get = 0 := rfl
theorem Ix.add_get (x c y) : (Ix.add x c y).get = x.get + c • y.get := funext fun a => by simp
@[simp] theorem Ix.get_one (a v b) : (Ix.one a v).get b = if b = a then v else 0 := by rw [one, get_put, get]; split_ifs <;> first | rfl | omega
theorem Hom.nil (h : Hom S φ) {x : Ex} (e : x.nil) : φ x = 0 := by cases x <;> simp_all [Ex.nil, h.zero]
theorem Hom.total (h : Hom S φ) (n l) : φ (total S n l) = (l.map φ).sum := by
  have a (l n s) : ((sixteens S l n s).map φ).sum = φ s + (l.map φ).sum := by fun_induction sixteens S l n s <;> simp [*, h.sum, add_assoc]
  have b (l : List Ex) (s) : φ (l.foldl (.sum S) s) = φ s + (l.map φ).sum := by induction l generalizing s <;> simp [*, h.sum, add_assoc]
  have c (n l) : φ (tree S n l) = (l.map φ).sum := by fun_induction tree S n l <;> simp [*, h.zero]
  have i (x : Ex) (l : List Ex) := ((List.perm_orderedInsert (·.deep < ·.deep) x l).map φ).sum_eq
  have d (n l) : φ (flattest (.sum S) (.const 0) n l) = (l.map φ).sum := by fun_induction flattest (.sum S) (.const 0) n l <;> simp [*, h.zero, h.sum, add_assoc]
  unfold Tape.total; split; · simp
  · simp [h.sum]
  rw [d, i, List.map_cons, List.sum_cons, c, ← List.sum_append, ← List.map_append, List.take_append_drop, ((List.mergeSort_perm ..).map φ).sum_eq]
theorem Hom.raised (h : Hom S φ) (x n) : φ (raised S x n) = φ x ^ n := by
  fun_induction Tape.raised S x n
  · simp [h.one]
  · simp
  all_goals rename_i n _ _ y _ ih; simp only [h.prod, y, ih, ← pow_add, ← pow_succ']; congr 1; omega

@[simp] theorem weigh_nil : weigh φ [] G = 0 := rfl
@[simp] theorem weigh_cons (e) : weigh φ (e :: es) G = φ e.2 * G e.1.get + weigh φ es G := rfl
@[simp] theorem weigh_append : weigh φ (es ++ gs) G = weigh φ es G + weigh φ gs G := by simp [weigh]
theorem weigh_congr (h : ∀ e ∈ es, G e.1.get = G' e.1.get) : weigh φ es G = weigh φ es G' := congrArg List.sum (List.map_congr_left fun e m => by rw [h e m])
theorem weigh_perm (h : es.Perm gs) : weigh φ es G = weigh φ gs G := (h.map _).sum_eq
theorem weigh_mul (c) : weigh φ es (c * G ·) = c * weigh φ es G := by induction es <;> simp [*]; ring
theorem weigh_add : weigh φ es (fun x => G x + G' x) = weigh φ es G + weigh φ es G' := by induction es <;> simp [*]; ring
@[simp] theorem weigh_zero : weigh φ es (fun _ => 0) = 0 := by simp [weigh]
theorem weigh_swap (H : At → At → Z) : weigh φ es (fun x => weigh φ gs (H x)) = weigh φ gs fun y => weigh φ es (H · y) := by induction es <;> simp [*, weigh_add, weigh_mul]
theorem weigh_map (f : Ix → Ix) : weigh φ (es.map fun e => (f e.1, e.2)) G = (es.map fun e => φ e.2 * G (f e.1).get).sum := by simp [weigh, Function.comp_def]
theorem weigh_run (h : Hom S φ) (n d) : weigh φ (Body.run n d).all G = ∑ t ∈ Finset.range n, G ((t : ℤ) • d.get) := by
  induction n with | zero => rfl | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [Body.all, List.range_succ, h.one, Ix.add_get]
theorem weigh_filter (p : Ix × Ex → Bool) (h : ∀ e ∈ es, ¬p e → φ e.2 * G e.1.get = 0) : weigh φ (es.filter p) G = weigh φ es G := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.filter_cons, weigh_cons, ← ih fun x m => h x (.tail _ m)]; split; exacts [rfl, by rw [h e (.head _) ‹_›, zero_add]]
theorem weigh_collect (h : Hom S φ) : weigh φ (collect S es) G = weigh φ es G := by
  have a (es : Entries) (i : Ix) (xs : List Ex) (out) : weigh φ (bunch S es i xs out) G = weigh φ es G + (xs.map φ).sum * G i.get + weigh φ out G := by
    fun_induction bunch S es i xs out <;> simp [*, h.total] <;> ring
  rw [← weigh_perm (List.mergeSort_perm es fun a b => (compare a.1 b.1).isGE), collect]; split <;> simp [*]; ring

/-- The sums of one index of each list. -/
inductive Reach : List Entries → At → Prop
  | nil : Reach [] 0
  | cons {f fs e r} : e ∈ f → Reach fs r → Reach (f :: fs) (e.1.get + r)
theorem den_congr : ∀ {fs o o'}, (∀ r, Reach fs r → g (o + r) = g' (o' + r)) → den φ fs o g = den φ fs o' g'
  | [], _, _, h => by simpa [den] using h 0 .nil
  | _ :: _, _, _, h => weigh_congr fun e m => den_congr fun r hr => by simpa only [add_assoc] using h _ (.cons m hr)
theorem den_zero : ∀ fs o, den φ fs o (fun _ => 0) = 0 | [], _ => rfl | _ :: fs, _ => by simp [den, den_zero fs]
theorem den_mul (c) : ∀ fs o, den φ fs o (c * g ·) = c * den φ fs o g | [], _ => rfl | _ :: fs, _ => by simp [den, den_mul c fs, weigh_mul]
theorem den_perm {fs gs} (h : List.Perm fs gs) : den φ fs o g = den φ gs o g := by
  induction h generalizing o with
  | nil => rfl
  | cons _ _ ih => simp only [den, ih]
  | swap => simp only [den]; rw [weigh_swap]; simp only [add_right_comm]
  | trans _ _ a b => exact a.trans b
theorem den_append : ∀ fs gs o, den φ (fs ++ gs) o g = den φ fs o (den φ gs · g) | [], _, _ => rfl | _ :: fs, _, _ => by simp only [List.cons_append, den, den_append fs]
theorem Fac.level {f : Fac} {a} (h : ¬f.has a) : ∀ e ∈ f.body.all, e.1.get a = 0 := fun e m => by have := f.ok e m a; simp [has] at h; omega
theorem reach_ok (a) : ∀ {fs : List Fac} {r} {x lo hi : ℤ} {k : ℕ}, Reach (lists fs) r → lo ≤ x → x ≤ hi → ↑k ∣ x - lo →
    (reach a fs lo hi k).1 ≤ x + r a ∧ x + r a ≤ (reach a fs lo hi k).2.1 ∧ ↑(reach a fs lo hi k).2.2 ∣ x + r a - (reach a fs lo hi k).1
  | [], _, _, _, _, _, .nil, a, b, c => by simp [reach, *]
  | f :: fs, _, x, lo, hi, k, .cons (e := e) m h, b, c, d => by
    rw [reach, Pi.add_apply, ← add_assoc]; split
    · have := f.ok e m a
      refine reach_ok a h (by omega) (by omega) ?_
      rw [add_sub_add_comm, gcd_eq]
      exact ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left ..)).trans d).add ((Int.natCast_dvd.2 (Nat.gcd_dvd_right ..)).trans this.2.2)
    · rw [Fac.level ‹_› e m, add_zero]; exact reach_ok a h b c d
theorem Mono.reach_ok (p : Mono) (a) {r} (h : Reach (lists p.fs) r) : (p.reach a).1 ≤ p.off.get a + r a ∧ p.off.get a + r a ≤ (p.reach a).2.1 ∧ ↑(p.reach a).2.2 ∣ p.off.get a + r a - (p.reach a).1 :=
  Tape.reach_ok a h le_rfl le_rfl (by simp)
theorem Mono.den_congr {p : Mono} (h : ∀ r, Reach (lists p.fs) r → g (p.off.get + o + r) = g' (p.off.get + o' + r)) : p.den φ o g = p.den φ o' g' := congrArg _ (Tape.den_congr h)

theorem Mono.den_cons (p : Mono) (f : Fac) : den φ { p with fs := f :: p.fs } o g = weigh φ f.body.all fun x => p.den φ (o + x) g := by
  simp only [den, lists, List.map_cons, Tape.den, weigh_mul, add_assoc]
theorem Mono.den_pull {p : Mono} {i q} (e : pull i p.fs = some q) : p.den φ o g = weigh φ q.1.body.all fun x => den φ { p with fs := q.2 } (o + x) g :=
  (congrArg _ (den_perm ((pull_perm e).map _))).trans (den_cons { p with fs := q.2 } q.1)
theorem Mono.den_off (p : Mono) (c d) : den φ { p with off := p.off.add c d } o g = p.den φ (o + c • d.get) g := by simp only [den, Ix.add_get]; congr 2; abel
@[simp] theorem Mono.times_win (p : Mono) (b) : (p.times S b).win = p.win := by unfold times; (repeat' split) <;> rfl
theorem Mono.den_times (h : Hom S φ) (p : Mono) (b) : (p.times S b).den φ o g = weigh φ b.all fun x => p.den φ (o + x) g := by
  unfold times; split
  · split
    · simp [*, weigh_run h, den, h.prod, h.int]; ring
    split
    · simp [*, weigh_run h]
    · exact p.den_cons _
  rename_i es
  rw [Body.all, ← weigh_filter (!·.2.nil) fun e _ m => by rw [h.nil (by simpa using m), zero_mul]]
  split <;> rename_i e <;> rw [e]
  · simp [den, h.zero]
  · simp [den, h.prod, Ix.add_get, add_right_comm, add_assoc]; ring_nf
  · rename_i x l _
    refine (den_cons { p with off := p.off.add 1 (across min x.1 l) } (.list _ _)).trans ?_
    simp only [den_off, Fac.list, Body.all]; split
    · simp [*]
    · simp [weigh, Ix.add_get, add_assoc, Function.comp_def]
@[simp] theorem Mono.moved_win (p : Mono) (j f t off) : (p.moved S j f t off).win = p.win := by
  unfold moved; induction p.fs with | nil => rfl | cons g _ ih => rw [List.foldr_cons]; split <;> simp [ih]
/-- New indices whose image under one linear map is that of the old under another. -/
theorem Mono.den_moved (h : Hom S φ) (p : Mono) (M N : At →ₗ[ℤ] At) {j f t off} (level : ∀ q ∈ p.fs, ∀ e ∈ q.body.all, e.1.get j = 0 → N e.1.get = M e.1.get)
    (move : ∀ q ∈ p.fs, ∀ e ∈ q.body.all, ∀ (x : Ix) (c : ℤ), e.1.get = c • x.get → N (c • (f q x).get) = M (c • x.get)) (start : N (off.get + o') = M (p.off.get + o)) :
    (p.moved S j f t off).den φ o' (g ∘ N) = p.den φ o (g ∘ M) := by
  obtain ⟨s, x, off', win, fs⟩ := p
  unfold moved
  induction fs generalizing o o' with
  | nil => simp [den, lists, Tape.den, start]
  | cons q fs ih =>
    replace ih o o' := ih (o := o) (o' := o') (fun q m => level q (.tail _ m)) (fun q m => move q (.tail _ m))
    have next {x y : At} (e : N y = M x) : N (off.get + (o' + y)) = M (off'.get + (o + x)) := by rw [← add_assoc, ← add_assoc, map_add, start, e, ← map_add]
    rw [List.foldr_cons, den_cons ⟨s, x, off', win, fs⟩]; split
    · rw [den_times h]
      have move := move q (.head _)
      cases b : q.body <;> rw [b] at move
      · simp only [weigh_run h]
        exact Finset.sum_congr rfl fun t m => ih _ _ (next (move _ (List.mem_map_of_mem (List.mem_range.2 (Finset.mem_range.1 m))) _ _ (by simp [Ix.add_get])))
      · have this (l G) : weigh φ (if t then collect S l else l) G = weigh φ l G := by split; exacts [weigh_collect h, rfl]
        simp only [Body.all, this, weigh_map]
        exact congrArg List.sum (List.map_congr_left fun e m => congrArg _ (ih _ _ (next (by simpa using move e m e.1 1 (by simp)))))
    · exact (den_cons _ _).trans (weigh_congr fun e m => ih _ _ (next (level q (.head _) e m (Fac.level ‹_› e m))))
/-- x + x_j d. -/
def sliding (j : ℕ) (d : Ix) : At →ₗ[ℤ] At := .id + (LinearMap.proj j).smulRight d.get
@[simp] theorem sliding_at (j d x a) : sliding j d x a = x a + x j * d.get a := rfl
theorem Mono.den_slide (h : Hom S φ) (p : Mono) {j d t} (e : o j = 0) : (p.slide S j d t).den φ o g = p.den φ o (g ∘ sliding j d) :=
  p.den_moved h (sliding j d) .id (fun _ _ _ _ z => by ext a; simp [z]) (fun _ _ _ _ x c _ => by ext a; simp [Ix.slide]; ring) (by ext a; simp [Ix.slide, e]; ring)
end KL.Tape
