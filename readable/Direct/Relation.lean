-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for values at matching indices, and for the steps by which a function declares tables and constraints. -/
import Direct.Ledger
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Finset Function
variable [Setting] {x : Both} {D E : Dict} {a b : Tensor.V} {f g : Env → ℤ} {t : Grid.V} {c : Spec.Cell} {A B : Axes} {v : Var}
  {η : Place} {e : Env} {n : Nm} {groups : List Axes} {ixs : List Spec.Ix} {k first : ℕ}
theorem cast_zero {z : ℤ} : (z : F) = 0 ↔ Spec.prime ∣ z := by rw [ZMod.intCast_zmod_eq_zero_iff_dvd, prime_val]; rfl
theorem two_ne : (2 : F) ≠ 0 := fun h => absurd (cast_zero.1 (by exact_mod_cast h : ((2 : ℤ) : F) = 0)) (by rw [prime_val]; decide)
theorem cast_inj {y z : ℤ} (a : 2 * |y| < Spec.prime) (b : |z| ≤ 2 ^ 126) (h : (y : F) = z) : y = z :=
  eq_of_small (cast_zero.1 (by push_cast; rw [h, sub_self])) a b
theorem size_newName (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) (w : Axis) : (newName A B w).size = w.size := by
  unfold newName; cases h : (A.zip B).lookup w with
  | none => rfl
  | some u => obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 h; exact (s (w, u) (by simp [e])).symm
theorem pos_of_volume (h : 0 < Readable.volume A) : ∀ a ∈ A, 0 < a.size := fun a m =>
  Nat.pos_of_dvd_of_pos (List.dvd_prod (List.mem_map_of_mem m)) h
theorem Dict.Valid.proper (V : Dict.Valid ((v, A) :: D)) : Proper A :=
  ⟨V.head, fun a m => V.bare a (by simp [Dict.axes, m]), pos_of_volume (by rw [V.size (v, A) List.mem_cons_self]; omega)⟩
namespace Is
theorem of {φ} (k : Has a x.θ φ) (s : ∀ η e, Match D η e → φ η = g e) : Is x D a g := ⟨k.1, fun η e m => (k.2 η m.range).trans (s η e m)⟩
theorem has (h : Is x D a f) : Has a x.θ (a.val x.θ) := .self h.1
theorem number {z : ℤ} : Is x D (Tensor.number.V z) fun _ => z := of (.number (by simp)) fun _ _ _ => by simp
theorem congr (h : Is x D a f) (s : ∀ η e, Match D η e → f e = g e) : Is x D a g := ⟨h.1, fun η e m => s η e m ▸ h.2 η e m⟩
theorem mono (h : Is x D a f) (s : D ⊆ E) : Is x E a f := ⟨h.1, fun η e m => h.2 η e (m.mono s)⟩
theorem pull (h : Is x D a f) (φ : Env → Env) (s : ∀ η e, Match E η e → Match D η (φ e)) : Is x E a fun e => f (φ e) :=
  ⟨h.1, fun η e m => h.2 η _ (s η e m)⟩
theorem add (h : Is x D a f) (h' : Is x D b g) : Is x D (a + b) fun e => f e + g e := of (h.has.add h'.has) fun η e m => by simp [h.2 η e m, h'.2 η e m]
theorem mul (h : Is x D a f) (h' : Is x D b g) : Is x D (a * b) fun e => f e * g e := of (h.has.mul h'.has) fun η e m => by simp [h.2 η e m, h'.2 η e m]
theorem neg (h : Is x D a f) : Is x D (-a) fun e => -f e := (h.mul (number (z := -1))).congr fun _ _ _ => by simp
theorem sub (h : Is x D a f) (h' : Is x D b g) : Is x D (a - b) fun e => f e - g e := h.add h'.neg
theorem ofNat : Is x D (OfNat.ofNat k) fun _ => k := number (z := k)
theorem natCast : Is x D (k : Tensor.V) fun _ => k := number (z := k)
theorem intCast {z : ℤ} : Is x D (z : Tensor.V) fun _ => z := number
theorem pow (h : Is x D a f) : Is x D (a ^ k) fun e => f e ^ k := by
  have (k) {b g} (h' : Is x D b g) : Is x D ((List.replicate k a).foldl (· * ·) b) fun e => g e * f e ^ k := by
    induction k generalizing b g with
    | zero => simpa using h'
    | succ k ih => exact (ih (h'.mul h)).congr fun _ _ _ => by ring
  exact (this k (ofNat (k := 1))).congr fun _ _ _ => by simp
theorem scaled (h : Is x D a f) : Is x D (Tensor.scaled.V (2 ^ k) a) fun e => 2 ^ k * f e := of (h.has.scaled (by simp)) fun η e m => by
  rw [h.2 η e m, show (2 : ℚ) ^ k = (2 ^ k : ℤ) by simp, Rat.cast_intCast, Int.cast_mul]
theorem added' {l fs} (h : List.Forall₂ (Is x D) l fs) : Is x D (added.V l) fun e => (fs.map (· e)).sum := by
  have {b g} (h' : Is x D b g) : Is x D (l.foldl (· + ·) b) fun e => g e + (fs.map (· e)).sum := by
    induction h generalizing b g with
    | nil => simpa using h'
    | cons p _ ih => exact (ih (h'.add p)).congr fun _ _ _ => by simp [add_assoc]
  exact (this (ofNat (k := 0))).congr fun _ _ _ => by simp
theorem added {α} {l : List α} {a : α → Tensor.V} {f : α → Env → ℤ} (h : ∀ y ∈ l, Is x D (a y) (f y)) :
    Is x D (added.V (l.map a)) fun e => (l.map (f · e)).sum :=
  (added' (fs := l.map f) (by simpa [List.forall₂_same] using h)).congr fun _ _ _ => by simp [Function.comp_def]
theorem weighed {cs : List ℤ} {l fs} (h : List.Forall₂ (Is x D) l fs) :
    Is x D (weighed.V cs l) fun e => (cs.zipWith (fun c f => c * f e) fs).sum := by
  refine (added' (fs := cs.zipWith (fun c f e => c * f e) fs) ?_).congr fun _ _ _ => by simp [List.map_zipWith]
  induction h generalizing cs with
  | nil => simp
  | cons p _ ih => cases cs; exacts [.nil, .cons (intCast.mul p) ih]
theorem sums (E : Dict) (h : Is x (E ++ D) a f) (V : Dict.Valid (E ++ D)) (p : A.Perm E.axes) :
    Is x D (Tensor.summed.V a A) (Spec.summed (E.map (·.1)) f) := by
  have U := V.sub (List.sublist_append_left ..)
  exact of (h.has.summed (p.nodup_iff.2 U.nodup) fun a m => U.bare a (p.subset m)) fun η e m => (sumOn_perm p).trans (m.sumOn V h.2)
theorem _root_.Readable.Direct.Is.sum (v : Var) (h : Is x ((v, A) :: D) a f) (V : Dict.Valid ((v, A) :: D)) :
    Is x D (Tensor.summed.V a A) fun e => ∑ i ∈ range (v.top + 1), f (update e v i) := sums [(v, A)] h V (by simp [Dict.axes])
theorem fix (v : Var) (h : Is x ((v, A) :: D) a f) (V : Dict.Valid ((v, A) :: D)) (le : k ≤ v.top) :
    Is x D (Tensor.fix.V a A k) fun e => f (update e v k) := by
  refine of (h.has.fix V.proper) fun η e m => ?_
  rw [sumOn_index (g := fun i => if i = k then (f (update e v i) : F) else 0) V.head m.range fun ξ r u => by rw [h.2 _ _ (m.cons V r u)]]
  simp [V.size (v, A) List.mem_cons_self, Nat.lt_succ_of_le le]
theorem rename (h : Is x D a f) (p : Bare A) (q : Bare B) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size) (m : ∀ y ∈ D, (y.1, y.2.map (newName A B)) ∈ E) :
    Is x E (Tensor.rename.V a A B) f := of (h.has.rename p q s) fun η e u => h.2 _ e ⟨fun w z => size_newName s w ▸ u.range _ (size_newName s w ▸ z), u.ok,
    fun y z => have i := index_map (η := η) (A := y.2) _ fun w _ => size_newName s w; i.1 ▸ i.2 ▸ u.same _ (m y z)⟩
theorem named (h : Is x D a f) {name} : Is x D (Tensor.named.V a name (Tensor.sized.V a false) false) f := by
  rw [h.1.sized]; exact of (h.has.named h.1.axes fun _ m _ => m) h.2
theorem shows {y : Atom.V} {φ} (h : Shows y A φ) (s : ∀ η e, Match D η e → φ η = g e) : Is x D y g := of (h.2 _) s
theorem called (G : a.Good) (h : Called x n groups a) (s : Spells D ixs groups) : Is x D a ((Spec.Ex.leaf n ixs).val x.W) := ⟨G, fun η e m => by
  rw [h η m.range, Ex.val_leaf, s η e m]⟩
theorem run (h : Sits x D t c) (w : first + k ≤ t.table.width) : Is x D (t.run first k) ((c.number first k).val x.W) := of (.run h.1 w) fun η e m => by
  simp only [Cell.val_number, spell]; push_cast; exact sum_congr rfl fun i hi => by rw [h.2 η e m _ (by have := mem_range.1 hi; omega)]
theorem zero_at (h : Is x D a f) (m : Match D η e) : a.val x.θ η = 0 ↔ Spec.prime ∣ f e := by rw [h.2 η e m, cast_zero]
theorem product_at (h : Is x D a f) (h' : Is x D b g) (m : Match D η e) : a.val x.θ η * b.val x.θ η = 0 ↔ Spec.prime ∣ f e * g e := by
  rw [h.2 η e m, h'.2 η e m, ← Int.cast_mul, cast_zero]
theorem zero (h : Is x D a f) (V : D.Valid) : (∀ η, InRange η → a.val x.θ η = 0) ↔ ∀ e, Ok e → Spec.prime ∣ f e := V.forall_iff fun _ _ => h.zero_at
theorem called_iff (h : Is x D a f) (V : D.Valid) (s : Spells D ixs groups) :
    Called x n groups a ↔ ∀ e, Ok e → Spec.prime ∣ x.W n (vals e ixs) - f e := V.forall_iff fun η e m => by
  rw [h.2 η e m, ← s η e m, ← cast_zero, Int.cast_sub, sub_eq_zero, eq_comm]
/-- For a stored quotient y. -/
theorem called_div (h : Is x D a f) (V : D.Valid) (s : Spells D ixs groups) {y} (q : ∀ θ φ, Has (a / (2 ^ k : ℕ)) θ φ → Has y θ φ) :
    y.Good ∧ (Called x n groups y ↔ ∀ e, Ok e → Spec.prime ∣ 2 ^ k * x.W n (vals e ixs) - f e) := by
  have p : (2 : F) ^ k ≠ 0 := pow_ne_zero _ two_ne
  have := q _ _ (h.has.scaled (c := 1 / (2 ^ k : ℕ)) (by simpa [-Nat.cast_pow, Rat.inv_natCast_den] using (by simpa using p : ((2 ^ k : ℕ) : F) ≠ 0)))
  refine ⟨this.1, V.forall_iff fun η e m => ?_⟩
  rw [this.2 η m.range]; dsimp only; rw [h.2 η e m, ← s η e m, ← cast_zero, one_div, Rat.cast_inv_nat, inv_mul_eq_iff_eq_mul₀ (by simpa using p)]
  push_cast; rw [sub_eq_zero, eq_comm]
theorem of_has (h : Is x D a f) (q : ∀ θ φ, Has a θ φ → Has b θ φ) : Is x D b f := of (q _ _ h.has) h.2
theorem small_at (h : Is x D a ((Spec.Ex.leaf n ixs).val x.W)) (m : Match D η e) (le : k ≤ 94) :
    Small (2 ^ k) (a.val x.θ η) ↔ -2 ^ k ≤ x.W n (vals e ixs) ∧ x.W n (vals e ixs) ≤ 2 ^ k := by
  rw [h.2 η e m, Ex.val_leaf]
  refine ⟨fun ⟨z, a, b, c⟩ => ?_, fun ⟨a, b⟩ => ⟨_, a, b, rfl⟩⟩
  rw [cast_inj (x.small ..) ((abs_le.2 ⟨a, b⟩).trans (two_pow_le (by omega))) c]; exact ⟨a, b⟩
end Is
theorem Spread.sits (h : Spread x n groups t) (G : t.Good) (s : Spells D ixs groups) : Sits x D t ⟨n, ixs⟩ := ⟨G, fun η e m k w => by
  rw [h η m.range G.live k w, Cell.bits, s η e m]⟩
theorem Sits.mono (h : Sits x D t c) (s : D ⊆ E) : Sits x E t c := ⟨h.1, fun η e m => h.2 η e (m.mono s)⟩
theorem Sits.bits_at (h : Sits x D t c) (m : Match D η e) : (∀ k < t.table.width, Bit (t.at x.θ η k)) ↔ Bits (c.bits x.W e) t.table.width := forall₂_congr fun k w => by
  rw [h.2 η e m k w]
  exact or_congr ⟨fun z => cast_inj (x.small ..) (by simp) (by simpa using z), fun z => by simp [z]⟩
    ⟨fun z => cast_inj (x.small ..) (by norm_num) (by simpa using z), fun z => by simp [z]⟩
theorem bits_run (w : first + k ≤ t.table.width) : Tensor.bits.V (t.run first k) = (List.range k).map fun i => t.run (first + i) 1 := by
  unfold Tensor.bits.V; rw [length_run w]; exact List.map_congr_left fun i m => plane_run w (List.mem_range.1 m)
theorem Sits.weighed (h : Sits x D t c) {cs : List ℤ} (w : first + k ≤ t.table.width) (l : cs.length ≤ k) :
    Is x D (weighed.V cs (Tensor.bits.V (t.run first k))) ((c.form first cs).val x.W) := by
  rw [bits_run w]
  refine (Is.weighed (fs := (List.range k).map fun i e => c.bits x.W e (first + i)) ?_).congr fun _ e _ => ?_
  · simpa [List.forall₂_same] using fun i hi => (Is.run (first := first + i) (k := 1) h (by omega)).congr fun _ _ _ => by simp
  · rw [Cell.val_form]; clear w
    induction cs generalizing k first with
    | nil => rfl
    | cons z cs ih =>
      obtain _ | k := k; · cases l
      simp [List.range_succ_eq_map, weigh, ← ih (k := k) (first := first + 1) (by simpa using l), Function.comp_def, add_assoc, add_comm 1]
theorem from_run (w : first + k ≤ t.table.width) (low) : Tensor.from.V (t.run first k) low = t.run (first + low) (k - low) := by
  unfold Tensor.from.V; simp [bits_run w, slice_run w]
theorem _root_.Readable.Shows.congr {y : Atom.V} {φ ψ} (h : Shows y A φ) (s : ∀ η, index A η < Readable.volume A → φ η = ψ η) : Shows y A ψ :=
  ⟨h.1, fun θ => ⟨(h.2 θ).1, fun η r => ((h.2 θ).2 η r).trans (s η (index_lt r (List.prod_pos fun _ m =>
    let ⟨a, u, e⟩ := List.mem_map.1 m; e ▸ (h.2 θ).1.axes.2.2 a (h.1 ▸ u))))⟩⟩
theorem makes_marking (b : Bare A) {p} : Makes (marking.V A p) (Shows · A fun η => if p (index A η) then 1 else 0) := (makes_numbers b (by simp [indicator])).mono fun y h => h.congr fun η i => by simp [indicator, i]
theorem makes_counting (b : Bare A) : Makes (counting.V A) (Shows · A fun η => index A η) := (makes_numbers b (by simp)).mono fun y h => h.congr fun η i => by simp [i]
/-- Builds the values of a sum of products from those of its parts in the context. -/
macro "values" : tactic => `(tactic| repeat' first
  | with_reducible (show Is _ _ _ _; assumption) | with_reducible apply Is.add | with_reducible apply Is.sub | with_reducible apply Is.mul | with_reducible apply Is.neg
  | with_reducible apply Is.pow | with_reducible apply Is.scaled | with_reducible exact Is.ofNat | with_reducible exact Is.natCast
  | with_reducible exact Is.intCast | ((with_reducible apply Is.run); assumption; omega)
  | ((with_reducible (apply Is.mono; assumption)); simp; done))
/-- The same for given values, leaving their equation at matching indices. -/
macro "values_at " η:ident e:ident m:ident : tactic => `(tactic| (apply Is.congr; (· values); intro $η $e $m))

theorem Gives.lifted {α β σ} {m : V α} {k : α → StateT σ V β} {s n Q R} (h : Gives m n Q) (g : ∀ a n', n ≤ n' → Q a n' → Gives (k a s) n' R) :
    Gives ((StateT.lift m >>= k : StateT σ V β) s) n R := h.bind g
theorem Gives.next {α β σ} {m : StateT σ V α} {k : α → StateT σ V β} {s n Q R} (h : Gives (m s) n Q)
    (g : ∀ y n', n ≤ n' → Q y n' → Gives (k y.1 y.2) n' R) : Gives ((m >>= k) s) n R := h.bind g
theorem Gives.forIn {α σ} {l : List α} {k : α → PUnit → StateT σ V (ForInStep PUnit)} {I : List α → σ → Prop} {s n} (start : I [] s)
    (h : ∀ done, ∀ y ∈ l, ∀ s n, I done s → Gives (k y ⟨⟩ s) n fun z _ => z.1 = .yield ⟨⟩ ∧ I (done ++ [y]) z.2) :
    Gives ((ForIn.forIn l ⟨⟩ k : StateT σ V _) s) n fun z _ => I l z.2 := by
  induction l generalizing I s n with
  | nil => exact .pure start
  | cons y l ih =>
    rw [List.forIn_cons]
    refine (h [] y (by simp) s n start).bind ?_
    rintro ⟨_, s'⟩ n' _ ⟨rfl, i⟩
    exact ih (I := fun d => I (y :: d)) i fun d z m => h (y :: d) z (by simp [m])
/-- The first plane and the number of planes of a field. -/
def offset : List (String × ℕ) → String → ℕ × ℕ
  | [], _ => (0, 0)
  | (name, n) :: l, key => if key = name then (0, n) else if key ∈ l.map (·.1) then (n + (offset l key).1, (offset l key).2) else (0, 0)
theorem lookup_fields (l : List (String × ℕ)) (key : String) :
    ((l.mapIdx fun i y => (y.1, ((l.take i).map (·.2)).sum, y.2)).lookup key).getD (0, 0) = offset l key := by
  have (l : List (String × ℕ)) (n : ℕ) : (l.mapIdx fun i y => (y.1, n + ((l.take i).map (·.2)).sum, y.2)).lookup key =
      if key ∈ l.map (·.1) then some (n + (offset l key).1, (offset l key).2) else none := by
    induction l generalizing n with
    | nil => rfl
    | cons y l ih =>
      simp only [List.mapIdx_cons, List.lookup_cons, List.take_succ_cons, List.map_cons, List.sum_cons, ← add_assoc, ih, offset, List.mem_cons]
      by_cases c : key = y.1
      · simp [c]
      · simp only [beq_false_of_ne c, c, false_or, if_false]; split <;> simp [add_assoc]
  have h := this l 0; simp only [zero_add] at h; rw [h]; split; · rfl
  cases l <;> simp_all [offset]
theorem bare_eq (h : Bare A) : Readable.bare A = A := (List.map_congr_left fun a m => by rw [← (h a m).2]; rfl).trans (List.map_id _)
theorem proper_of (h : proper A) (m : ∀ a ∈ A, a.masks = []) : Proper A := by
  simp only [proper, decide_eq_true_eq, List.all_eq_true] at h; exact ⟨h.1, fun a u => ⟨(h.2 a u).2, m a u⟩, fun a u => (h.2 a u).1⟩
theorem max_dvd {a n : ℕ} {l : List ℕ} (h : a ∣ n) (g : ∀ k ∈ l, k ∣ n) : max a (l.getLastD 0) ∣ n := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l, k, rfl⟩; · simpa
  rcases max_choice a ((l.concat k).getLastD 0) with e | e <;> rw [e]; exacts [h, g _ (by simp)]
theorem chunksOf_none {C} (a : Bare A) (b : Bare B) (c : Bare C) : chunksOf.V A B C = none := by
  unfold chunksOf.V; extract_lets parts all live
  have p {A} (a : Bare A) : Unmasked (parts A) := by
    have u : Unmasked (A.filter fun a => a.size > 1 ∨ a.masks ≠ []) := fun v m => (a v (List.mem_filter.1 m).1).2
    unfold parts; generalize A.filter _ = l at u
    induction l with
    | nil => nofun
    | cons v l ih =>
      obtain ⟨x, y⟩ := List.forall_mem_cons.1 u; have := ih y
      rw [List.foldr_cons]; generalize l.foldr _ _ = k at this
      cases k <;> simp_all [Unmasked]
  exact if_pos (List.flatMap_eq_nil_iff.2 fun v m => by rw [List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨p a, p c⟩, b.unmasked⟩ v m]; rfl)
theorem _root_.Readable.Grid.V.Good.sized (G : t.Good) : Grid.sized.V t = Grid.axes.V t :=
  List.ext_getElem (by simp [Grid.sized.V, masked]) fun i _ h => by
    have : t.masks[i]?.getD [] = [] := by cases e : t.masks[i]?; exacts [rfl, G.masks _ (List.mem_of_getElem? e)]
    simp only [Grid.sized.V, masked, List.getElem_mapIdx, this]
    exact congrArg (Axis.mk _ _ _ _) (G.axes.2.1 _ (List.getElem_mem h)).2.symm
theorem overAll_pick (p : Proper A) (r : InRange η) (o : Values) :
    (overAll (sizes A) fun js => (if index A η = flat.V A js then 1 else 0) * o js) = o (A.map η) := by
  rw [overAll_sizes (η := η) p.1, sumOn_index (g := fun k => if index A η = k then o (A.map η) else 0) p.1 r fun ξ s _ => ?_]
  · simp [index_lt r p.volume_pos]
  · rw [flat_map']; split; swap; · simp
    rw [one_mul, List.map_congr_left (index_inj r s p.volume_pos ‹_›)]
theorem nodup_eraseDups (l : List ℕ) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with | _ n ih
  cases l with
  | nil => simp
  | cons a l => rw [List.eraseDups_cons]; exact List.nodup_cons.2 ⟨by simp, ih _ (h ▸ Nat.lt_succ_of_le (List.length_filter_le ..)) _ rfl⟩
theorem found_ids {α} {ids : List ℕ} {l : List α} (φ : α → ℕ) (h : (ids.filterMap fun i => l.find? (φ · = i)).length = ids.length) :
    (ids.filterMap fun i => l.find? (φ · = i)).map φ = ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have := List.length_filterMap_le (fun i => l.find? (φ · = i)) ids
    cases e : l.find? (φ · = i) <;> simp only [List.filterMap_cons, e, List.length_cons] at h ⊢; · omega
    rw [List.map_cons, ih (by omega), show φ _ = i by simpa using List.find?_some e]
/-- The weights of one oracle. -/
structure Stocked (oracle : ℕ) (y : Model.Shape × ℕ) (w : Atom.V) : Prop where
  (name : w.name = y.1.name) (bounded : Bordered w (y.1.rows ++ y.1.columns)) (reads : w.reads = [oracle]) (bits : w.bits = y.1.bits)
  kind : ∃ line, w.kind = .weight oracle y.2 y.1.rows.length line
  val : ∀ θ, Val w θ fun η => ind (Alive (y.1.rows ++ y.1.columns) η) * θ oracle [y.2, index w.axes η]
theorem Stocked.fair {o y w} (h : Stocked o y w) : (w : Tensor.V).Fair := (h.val 0).1
theorem Stocked.dead {o y w θ} (h : Stocked o y w) (r : InRange η) (d : ¬Alive (y.1.rows ++ y.1.columns) η) : (w : Tensor.V).val θ η = 0 := by
  rw [(h.val θ).2 η r]; dsimp only; rw [ind_neg d, zero_mul]
theorem Stocked.axes {o y w} (h : Stocked o y w) (u : Unmasked (y.1.rows ++ y.1.columns)) : w.axes = y.1.rows ++ y.1.columns := h.bounded.1.1.trans u.bare
theorem Stocked.has {o y w θ} (h : Stocked o y w) (u : Unmasked (y.1.rows ++ y.1.columns)) : Has w θ fun η => θ o [y.2, index w.axes η] :=
  h.bounded.has u (h.val θ) fun _ => id
theorem gives_declare {shapes width n} {r : Relation.V} (b : ∀ y ∈ shapes, Fitted (y.rows ++ y.columns)) (d : (r.weights.map (·.name)).Nodup) :
    Gives (declare.V shapes width r) n fun y n' => (n ≤ y.1 ∧ y.1 < n') ∧ (y.2.weights.map (·.name)).Nodup ∧
      ∃ ws, List.Forall₂ (Stocked y.1) shapes.zipIdx ws ∧ y.2 = { r with weights := r.weights ++ ws } := by
  refine Gives.fresh.lifted fun o n' _ i => ?_
  refine (Gives.forIn (I := fun done s => (s.weights.map (·.name)).Nodup ∧ ∃ ws, List.Forall₂ (Stocked o) done ws ∧
    s = { r with weights := r.weights ++ ws }) ⟨d, [], .nil, by simp⟩ ?_).next fun _ _ le p => .pure ⟨⟨i.1, i.2.trans_le le⟩, p⟩
  rintro done y m _ _ ⟨u, ws, f, rfl⟩
  refine Gives.fresh.lifted fun _ _ _ _ => Gives.require.bind fun _ _ _ p => .pure ⟨rfl, ?_, ws ++ [_], List.rel_append f (.cons ?_ .nil), by rw [← List.append_assoc]⟩
  all_goals obtain ⟨p, q⟩ := of_decide_eq_true p
  · rw [List.map_append]; exact u.append (by simp) (by simpa [Atom.laid.V, -List.mem_append, -List.map_append, -List.all_append] using q)
  · have z := b y.1 (List.fst_mem_of_mem_zipIdx m); have e : masked (Readable.bare _) _ = y.1.rows ++ y.1.columns := masked_bare
    have P θ := val_weight (θ := θ) (proper_of p unmasked_bare) rfl (.head _) rfl ⟨rfl, (congrArg Fitted e).mpr z, rfl, rfl, le_rfl⟩
    exact ⟨rfl, (congrArg (Bordered _) e).mp (P 0).1, rfl, rfl, ⟨_, rfl⟩, fun θ => (P θ).2.congr fun η _ => congrArg (fun A => ind (Alive A η) * _) e⟩
structure Fields (t : Grid.V) (fields : List (String × ℕ)) (hashed : Bool) : Prop where
  (good : t.Good) (width : t.table.width = (fields.map (·.2)).sum) (hashed : t.table.hashed = hashed)
  field : ∀ key, Grid.field.V t key = t.run (offset fields key).1 (offset fields key).2

variable [Booked] {α β : Type} {m : RV α} {Q Q' : α → Log → Prop}
omit [Booked] in
theorem mapIdxM_eq {M} [Monad M] [LawfulMonad M] (l : List α) (k : ℕ → α → M β) : l.mapIdxM k = l.zipIdx.mapM fun y => k y.2 y.1 := by
  have (l : List α) (acc : Array β) : List.mapIdxM.go k l acc = (acc.toList ++ ·) <$> (l.zipIdx acc.size).mapM fun y => k y.2 y.1 := by
    induction l generalizing acc <;> simp [List.mapIdxM.go, *]
  simp [List.mapIdxM, this]
theorem Steps.le {r n l r' n'} (h : Steps r n l r' n') : n ≤ n' := by induction h <;> omega
theorem Event.Step.earlier {v : Event} {r k n r' n'} (h : v.Step r n r' n') (le : k ≤ n) : v.Step r k r' n' := by
  cases v <;> first | exact h | exact ⟨⟨le.trans h.1.1, h.1.2⟩, h.2⟩
theorem Steps.earlier {r k n l r' n'} (h : Steps r n l r' n') (le : k ≤ n) : Steps r k l r' n' := by
  cases h with
  | nil a => exact .nil (le.trans a)
  | cons a b c => exact .cons (le.trans a) (b.earlier le) c
theorem Steps.append {r n l s k l' r' n'} (h : Steps r n l s k) (h' : Steps s k l' r' n') : Steps r n (l ++ l') r' n' := by
  induction h with
  | nil a => exact h'.earlier a
  | cons a b _ ih => exact .cons a b (ih h')
theorem Event.Step.weights {v : Event} {r n r' n'} (h : v.Step r n r' n') : r'.weights ⊆ r.weights := by
  cases v <;> simp only [Event.Step, changed] at h <;> (try casesm* _ ∧ _, ∃ _, _) <;> subst r' <;>
    first | exact List.Subset.refl _ | exact List.filter_sublist.subset
theorem Steps.weights {r n l r' n'} (h : Steps r n l r' n') : r'.weights ⊆ r.weights := by
  induction h with
  | nil => exact List.Subset.refl _
  | cons _ b _ ih => exact List.Subset.trans ih b.weights
theorem under_of (h : Grid.covered.V t A) : t.Under A := fun η l v m k c => by
  obtain e | ⟨big, u⟩ := of_decide_eq_true (List.all_eq_true.1 h v m); · simp [e] at c
  obtain ⟨w, i, u⟩ := List.any_eq_true.1 u; obtain ⟨e, s⟩ := of_decide_eq_true u
  have e : ({ v with masks := [] } : Axis) = { w with masks := [] } := (List.cons.inj e).1
  exact e ▸ l w (List.mem_filter.2 ⟨i, by simpa [← show v.size = w.size from congrArg (·.size) e] using big⟩) k (s c)
namespace Does
/-- One step on the state. -/
theorem step {P : α → Prop} {v : α → Event} (h : ∀ r n, Shaped r → Gives (m r) n fun y n' => (v y.1).Step r n y.2 n' ∧ P y.1) :
    Does m fun y l => l = [v y] ∧ P y := fun r n s => (h r n s).mono fun _ _ le q => ⟨_, .cons le q.1 (.nil le_rfl), rfl, q.2⟩
theorem pure {y} (h : Q y []) : Does (pure y) Q := fun _ _ _ => .pure ⟨[], .nil le_rfl, h⟩
theorem bind {k : α → RV β} {R} (h : Does m Q) (g : ∀ y l, Q y l → Does (k y) fun z l' => R z (l ++ l')) : Does (m >>= k) R := fun r n s => (h r n s).bind fun y n' _ ⟨l, a, q⟩ =>
  (g _ l q y.2 n' fun w z => s w (a.weights z)).mono fun _ _ _ ⟨_, b, p⟩ => ⟨_, a.append b, p⟩
theorem mono (h : Does m Q) (g : ∀ y l, Q y l → Q' y l) : Does m Q' := fun r n s => (h r n s).mono fun _ _ _ ⟨l, a, q⟩ => ⟨l, a, g _ l q⟩
/-- A step with one event, and one without. -/
theorem one {k : α → RV β} {R} {P : α → Prop} {v : α → Event} (h : Does m fun y l => l = [v y] ∧ P y)
    (g : ∀ y, P y → Does (k y) fun z l => R z (v y :: l)) : Does (m >>= k) R := h.bind fun y _ ⟨e, p⟩ => e ▸ g y p
theorem lift {m : V α} {P} (h : Makes m P) : Does (StateT.lift m) fun y l => l = [] ∧ P y := fun _ n _ => (h n).bind fun _ _ le p => .pure ⟨[], .nil le, rfl, p⟩
theorem made {m : V α} {P} {k : α → RV β} {S} (h : Makes m P) (g : ∀ y, P y → Does (k y) S) : Does (StateT.lift m >>= k) S :=
  (lift h).bind fun y _ ⟨e, p⟩ => e ▸ g y p
theorem fail : Does (StateT.lift V.fail) Q := fun _ _ _ => .fail
theorem require {b : Prop} {k : Unit → RV β} {S} (g : b → Does (k ()) S) : Does (StateT.lift (V.require b) >>= k) S :=
  made .require fun _ => g
theorem map {k : α → β} {S} (h : Does m fun y l => S (k y) l) : Does (k <$> m) S := h.bind fun _ _ p => pure (by simpa using p)
/-- The last step is followed by none. -/
theorem last (h : Does (m >>= Pure.pure) Q) : Does m Q := h
theorem assoc {γ} {k : α → RV β} {k' : β → RV γ} {S} (h : Does (m >>= fun y => k y >>= k') S) : Does ((m >>= k) >>= k') S := h
theorem pure_bind {y} {k : α → RV β} {S} (h : Does (k y) S) : Does (Pure.pure y >>= k) S := h
theorem ite {c} [Decidable c] {m'} (h : c → Does m Q) (h' : ¬c → Does m' Q) : Does (if c then m else m') Q := by split <;> solve_by_elim
theorem get : Does StateT.get fun r l => l = [.seen r] ∧ Shaped r := step fun _ _ s => .pure ⟨⟨rfl, rfl⟩, s⟩
theorem getClamps : Does StateT.get fun r l => l = [.clamps r.clamps r.clamps] ∧ True := step fun _ _ _ => .pure ⟨⟨rfl, rfl⟩, trivial⟩
theorem setClamps (φ : _ → _) : Does (StateT.modifyGet fun r => ((), { r with clamps := φ r.clamps })) fun _ l => ∃ old, l = [.clamps old (φ old)] :=
  fun r _ _ => .pure ⟨[.clamps r.clamps _], .cons le_rfl ⟨rfl, rfl⟩ (.nil le_rfl), _, rfl⟩
theorem optionMapM {k : α → RV β} {o : Option α} {S} (h : ∀ y, o = some y → Does (k y) fun z => S (some z)) (h' : o = none → S none []) :
    Does (o.mapM k) S := by
  cases o with
  | none => exact pure (h' rfl)
  | some y => exact map (h y rfl)
theorem mapM {k : α → RV β} {l : List α} {S : α → β → Log → Prop} (h : ∀ y ∈ l, Does (k y) (S y)) :
    Does (l.mapM k) fun zs log => ∃ all : List (β × Log), zs = all.map (·.1) ∧ log = all.flatMap (·.2) ∧
      List.Forall₂ (fun y z => S y z.1 z.2) l all := by
  induction l with
  | nil => exact pure ⟨[], rfl, rfl, .nil⟩
  | cons y l ih =>
    rw [List.mapM_cons]
    exact (h y (by simp)).bind fun z a p => (ih fun y m => h y (by simp [m])).bind fun _ _ ⟨all, u, w, q⟩ =>
      pure ⟨(z, a) :: all, by simp [u], by simp [w], .cons p q⟩
theorem mapIdxM {k : ℕ → α → RV β} {l : List α} {S : α × ℕ → β → Log → Prop} (h : ∀ y ∈ l.zipIdx, Does (k y.2 y.1) (S y)) :
    Does (l.mapIdxM k) fun zs log => ∃ all : List (β × Log), zs = all.map (·.1) ∧ log = all.flatMap (·.2) ∧
      List.Forall₂ (fun y z => S y z.1 z.2) l.zipIdx all := mapIdxM_eq l k ▸ mapM h
theorem foldlM {k : β → α → RV β} {l : List α} {y} (I : List α → β → Log → Prop) (start : I [] y [])
    (h : ∀ done z rest s log, l = done ++ z :: rest → I done s log → Does (k s z) fun s' log' => I (done ++ [z]) s' (log ++ log')) :
    Does (l.foldlM k y) (I l) := by
  suffices ∀ rest done s log, l = done ++ rest → I done s log → Does (rest.foldlM k s) fun r log' => I l r (log ++ log') from
    this l [] y [] rfl start
  intro rest
  induction rest with
  | nil => exact fun done s log e i => pure (by simpa [e] using i)
  | cons z rest ih =>
    exact fun done s log e i => (h done z rest s log e i).bind fun s' a j => by simpa only [List.append_assoc] using ih _ s' _ (by simp [e]) j
theorem forM {k : α → RV PUnit} {l : List α} {S : α → Log} (h : ∀ y ∈ l, Does (k y) fun _ log => log = S y) :
    Does (l.forM k) fun _ log => log = l.flatMap S := by
  induction l with
  | nil => exact pure rfl
  | cons y l ih => exact (h y (by simp)).bind fun _ _ p => (ih fun y m => h y (by simp [m])).mono fun _ _ q => by simp [p, q]
/-- I holds of the items so far, the loop's state and the log. -/
theorem forIn {k : α → β → RV (ForInStep β)} {l : List α} {y} (I : List α → β → Log → Prop) (start : I [] y [])
    (h : ∀ done z rest s log, l = done ++ z :: rest → I done s log → Does (k z s) fun r log' => ∃ s', r = .yield s' ∧ I (done ++ [z]) s' (log ++ log')) :
    Does (forIn l y k) (I l) := by
  suffices ∀ rest done s log, l = done ++ rest → I done s log → Does (ForIn.forIn rest s k) fun r log' => I l r (log ++ log') from
    this l [] y [] rfl start
  intro rest
  induction rest with
  | nil => exact fun done s log e i => pure (by simpa [e] using i)
  | cons z rest ih =>
    intro done s log e i; rw [List.forIn_cons]
    refine (h done z rest s log e i).bind ?_
    rintro _ a ⟨s', rfl, j⟩
    simpa only [List.append_assoc] using ih _ s' _ (by simp [e]) j
theorem stored (n groups) {name} (p : Bare A) : Does (StateT.lift (stored.V name a A)) fun y l =>
    l = [.kept y n groups] ∧ (y.axes = A ∧ Proper A) ∧ ∀ θ f, Has a θ f → Has y θ f := step fun _ _ _ => (gives_stored p).bind fun _ _ _ q => .pure ⟨⟨⟨q.1.1 ▸ q.1.2, q.2.1⟩, rfl⟩, q.1, q.2.2⟩
theorem stored' (n groups) {name} (p : Bare A) : Does (StateT.lift (Readable.stored.V name a A)) fun y l =>
    l = [.kept y n groups] ∧ y.reach = 92 ∧ (y.axes = A ∧ Proper A) ∧ ∀ θ f, Has a θ f → Has y θ f :=
  step fun _ _ _ => (gives_stored' p.unmasked.fitted).bind fun _ _ _ ⟨h, r, ⟨_, _, e⟩, k⟩ => .pure ⟨⟨⟨h.1.1 ▸ h.1.2, r⟩, rfl⟩, e ▸ rfl,
    p.unmasked.bare ▸ h.1, fun θ f g => h.has p.unmasked (k θ f g.val) fun _ => .many⟩
theorem weight' {name} : Does (weight.V name) fun w l => l = [.weight w] ∧ w.name = name ∧ (w : Tensor.V).Fair ∧ Plainly w ∧
    (∀ n g, Booked.has name n g → w.axes = g.flatten) ∧
    ∀ n g A, Booked.on name n g A → Bordered w A ∧ ∀ θ η, InRange η → ¬Alive A η → (w : Tensor.V).val θ η = 0 := step fun r n s => by
  show Gives (((r.weights.find? (·.name = name)).getDM (StateT.lift V.fail) : RV _) r) _ _
  cases h : r.weights.find? (·.name = name) with
  | none => exact .fail
  | some w =>
    have e : w.name = name := by simpa using List.find?_some h
    exact .pure ⟨⟨List.mem_of_find?_eq_some h, rfl⟩, e, e ▸ s w (List.mem_of_find?_eq_some h)⟩
theorem weight {name} : Does (weight.V name) fun w l => l = [.weight w] ∧ w.name = name ∧ Plainly w ∧
    ∀ n g, Booked.has name n g → w.axes = g.flatten := weight'.mono fun _ _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
theorem change {φ} {v : Event} (h : ∀ r n r' n', changed r t φ r' → v.Step r n r' n') : Does (Grid.change.V t φ) fun _ l => l = [v] ∧ True :=
  step fun _ _ _ => Gives.require.bind fun _ _ _ p => .pure ⟨h _ _ _ _ ⟨by simpa using p, rfl⟩, trivial⟩
theorem zeroProducts {l} : Does (Grid.zeroProducts.V t l) fun _ log => log = [.entry t l] ∧ True := by
  unfold Grid.zeroProducts.V; extract_lets form
  have one (a) : Does (form a) fun f log => log = [] ∧ FormOf t a f := by
    unfold form FormOf; rcases Tensor.form?.V (Grid.form.V t 0 0 + a) with _ | ⟨u, f⟩
    exacts [fail, require fun p => pure ⟨rfl, ⟨u, rfl⟩, by simpa using p⟩]
  refine (mapM (S := fun p q log => log = [] ∧ FormOf t p.1 q.1 ∧ FormOf t p.2 q.2) fun p _ => ?_).bind ?_
  · exact (one p.1).bind fun _ _ a => (one p.2).bind fun _ _ b => pure ⟨by simp [a.1, b.1], a.2, b.2⟩
  · rintro _ _ ⟨all, rfl, rfl, h⟩
    rw [show all.flatMap (·.2) = [] by clear one; induction h <;> simp [-List.flatMap_eq_nil_iff, *]]
    exact change fun _ _ _ _ c => ⟨_, List.forall₂_map_right_iff.2 (h.imp fun _ _ => And.right), c⟩
theorem zeroProduct : Does (Grid.zeroProduct.V t a b) fun _ log => log = [.entry t [(a, b)]] ∧ True := zeroProducts
theorem bit : Does (Grid.bit.V t a) fun _ log => log = [.entry t [(a, a - 1)]] ∧ True := zeroProducts
theorem own : Does (Grid.rule.V t a) fun _ log => log = [.own t a] ∧ True :=
  require fun p => change fun _ _ _ _ => .intro (under_of p)
theorem whole {y} : Does (Grid.whole.V t y k) fun _ log => log = [.whole t y k] ∧ True :=
  require fun p => change fun _ _ _ _ => .intro fun θ η G d => by
    obtain ⟨p, q⟩ := of_decide_eq_true p
    have F := (Atom.V.good_iff.1 (fair_atom.1 G).1).1
    have : ¬y.kind.Whole y.name := by revert q; cases y.kind <;> simp [Kind.V.Whole]
    rw [val_atom, atom_val_eq, ind_neg, zero_mul]
    rw [eq_false this]; exact fun o => d (under_of p η (opened_false.1 (by rw [F.bare]; exact o)))
theorem rule {latest} : Does (rule.V a (Tensor.sized.V a true) latest) fun _ log => log = [.rule a] ∧ True := step fun _ _ _ => .pure ⟨⟨_, rfl⟩, trivial⟩
theorem ruled {latest} : Does (Readable.rule.V a A latest) fun _ log => log = [.ruled (Tensor.on.V a A)] ∧ True :=
  step fun _ _ _ => .pure ⟨⟨_, rfl⟩, trivial⟩
theorem hashLast {ts} : Does (hashLast.V ts) fun _ log => log = [.last ts] ∧ True := step fun _ _ _ => .pure ⟨rfl, trivial⟩
theorem takeUnhashed {among} : Does (takeUnhashed.V among) fun ts log => log = [.hashed among ts] ∧ True :=
  step fun _ _ _ => .pure ⟨by simp [Event.Step, Function.comp_def], trivial⟩
theorem spend {ws} : Does (spend.V ws) fun opened log => log = [.spent ws] ∧ opened.Nodup ∧ opened ⊆ ws.flatMap (·.reads) :=
  step fun _ _ _ => .pure ⟨rfl, (nodup_eraseDups _).filter _, fun _ m => List.mem_eraseDups.1 (List.mem_filter.1 m).1⟩
theorem take {ts oracles} : Does (take.V ts oracles) fun y log => log = [.taken y.1 y.2] ∧
    y.1.map (·.toGrid.table.id) = ts.map (·.table.id) ∧ (ts.map (·.table.id)).Nodup :=
  step fun r _ _ => Gives.require.bind fun _ _ _ p => .pure <| by
    obtain ⟨p, q⟩ := of_decide_eq_true p
    refine ⟨⟨_, (·.2.any (· ∈ ts.map (·.table.id) ++ oracles)), ⟨q, p⟩, List.filterMap_congr fun i m => ?_, ?_, ?_⟩, found_ids _ p, q⟩
    · simp only [List.partition_eq_filter_filter, List.find?_filter]; congr; funext y; by_cases c : y.toGrid.table.id = i <;> simp [-List.mem_map, c, m]
    · simp [-List.mem_map]
    · simp [-List.mem_map, Function.comp_def, ← Array.toList_inj]
variable [Outline]
theorem store (n groups) {name} (p : Bare (Model.tokens ++ A)) : Does (store.V name a A) fun y l =>
    l = [.kept y n groups] ∧ (y.axes = Model.tokens ++ A ∧ Proper (Model.tokens ++ A)) ∧ ∀ θ f, Has a θ f → Has y θ f := stored n groups p
theorem store' (n groups) {name} (p : Bare (Model.tokens ++ A)) : Does (Readable.store.V name a A) fun y l =>
    l = [.kept y n groups] ∧ y.reach = 92 ∧ (y.axes = Model.tokens ++ A ∧ Proper (Model.tokens ++ A)) ∧ ∀ θ f, Has a θ f → Has y θ f := stored' n groups p
theorem table (n groups) {name j1 along j2 slots lane fields hashed align fill lanes} (p : Bare (j1 ++ along ++ j2 ++ slots ++ lanes)) :
    Does (table.V name j1 along j2 slots lane fields hashed align fill lanes) fun t l => l = [.table t n groups] ∧ Fields t fields hashed ∧
      t.card = Model.card ∧ t.j1 = j1 ∧ t.along = along ∧ t.j2 = j2 ∧ t.slots = slots ∧ t.lanes = lanes := by
  refine step fun r _ _ => Gives.require.lifted fun _ _ le s => Gives.fresh.lifted fun id _ _ i => Gives.require.lifted fun _ _ le' q => .pure ?_
  simp only [Bare, List.forall_mem_append] at p
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := p
  refine (fun G : Grid.V.Good _ => ⟨⟨⟨le.trans i.1, i.2.trans_le le'⟩, ⟨G.fair, rfl⟩, rfl⟩, ⟨G, rfl, rfl, fun key => ?_⟩, rfl, bare_eq a, bare_eq b, bare_eq c, bare_eq d, rfl⟩) ?_; swap
  · exact congrArg (fun y : ℕ × ℕ => Grid.V.run _ y.1 y.2) (lookup_fields fields key)
  · refine ⟨proper_of (of_decide_eq_true q).1 ?_, ?_, (of_decide_eq_true s).2.1, ⟨by rw [bare_eq a], by rw [bare_eq b], ?_⟩, ⟨chunksOf_none a b c, rfl, rfl, rfl⟩,
      (of_decide_eq_true s).2.2.2⟩
    · simp only [Grid.axes.V, Grid.place.V, bare_eq a, bare_eq b, bare_eq c, bare_eq d, List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨⟨rfl, ⟨(a · · |>.2), (b · · |>.2)⟩, (c · · |>.2)⟩, (d · · |>.2)⟩, (e · · |>.2)⟩
    · simp only [List.forall_mem_map, List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨⟨⟨rfl, (a · · |>.2)⟩, (b · · |>.2)⟩, (c · · |>.2)⟩, (d · · |>.2)⟩
    · rw [bare_eq c, bare_eq d]; exact Nat.div_mul_cancel (max_dvd (by simp) fun k m => (of_decide_eq_true (List.mem_filter.1 m).2).2.1)
end Does
/-- Takes the steps of a twin that need no choice: constraints, requires (their facts are anonymous) and brackets. -/
macro "peel" : tactic => `(tactic| repeat (
  with_reducible first
    | refine Does.assoc ?_ | refine Does.pure_bind ?_ | refine Does.require fun _ => ?_ | exact Does.fail
    | refine Does.one Does.rule fun _ _ => ?_ | refine Does.one Does.own fun _ _ => ?_ | refine Does.one Does.whole fun _ _ => ?_
    | refine Does.one Does.zeroProduct fun _ _ => ?_ | refine Does.one Does.bit fun _ _ => ?_
    | refine Does.one Does.zeroProducts fun _ _ => ?_ | refine Does.one Does.hashLast fun _ _ => ?_
  try dsimp only))
variable {H H' R R' : Known} {l l' : Log} {names names' : List Nm} {tabs tabs' : List Tab}
theorem Known.after_append : H.after (l ++ l') x ↔ (H.after l).after l' x := by
  simp only [Known.after, List.forall_mem_append]; tauto
theorem Owns.mono (h : Owns H tabs t n groups l) (s : ∀ x, H' x → H x) (u : tabs ⊆ tabs') (w : l ⊆ l') : Owns H' tabs' t n groups l' :=
  let ⟨b, m, D, V, y, z, k⟩ := h
  ⟨b, u m, D, V, y, z, fun x a c η e p q => k x (s x a) (fun v i => c v (w i)) η e p fun v i => q v (w i)⟩
theorem Pins.mono (h : Pins H tabs t n groups l) (s : ∀ x, H' x → H x) (u : tabs ⊆ tabs') (w : l ⊆ l') : Pins H' tabs' t n groups l' :=
  let ⟨b, m, y, k⟩ := h
  ⟨b, u m, y, fun η r a => (k η r a).imp fun _ => .imp_right (.imp_right fun z x a c q => z x (s x a) (fun v i => c v (w i)) fun ξ s d v i => q ξ s d v (w i))⟩
theorem Prescribed.mono (h : Prescribed H tabs l) (s : ∀ x, H' x → H x) (u : tabs ⊆ tabs') : Prescribed H' tabs' l := by
  induction l generalizing H H' with
  | nil => trivial
  | cons v l ih => exact ⟨fun t n g e p => (h.1 t n g e p).mono s u (List.Subset.refl _), ih h.2 fun x a => ⟨s x a.1, a.2⟩⟩
theorem Prescribed.append (h : Prescribed H tabs l) (h' : Prescribed (fun x => H x ∧ ∀ v ∈ l, v.Kept x) tabs l') :
    Prescribed H tabs (l ++ l') := by
  induction l generalizing H with
  | nil => exact h'.mono (by simp) (List.Subset.refl _)
  | cons v l ih => exact ⟨fun t n g e p => (h.1 t n g e p).mono (fun _ => id) (List.Subset.refl _) (List.subset_append_left (v :: l) l'),
      ih h.2 (h'.mono (fun x a => ⟨a.1.1, List.forall_mem_cons.2 ⟨a.1.2, a.2⟩⟩) (List.Subset.refl _))⟩
/-- All tables of the log are hashed. -/
def AllHashed (l : Log) : Prop := ∀ t n g, .table t n g ∈ l → t.table.hashed = true
theorem AllHashed.prescribed (h : AllHashed l) : Prescribed H tabs l := by
  induction l generalizing H with
  | nil => trivial
  | cons v l ih => exact ⟨fun t n g e p => by simp [h t n g (by simp [e])] at p, ih fun t n g m => h t n g (by simp [m])⟩
/-- One prescribed table among hashed ones. -/
theorem Prescribed.single (h : AllHashed l) (h' : AllHashed l') (o : Owns (fun x => H x ∧ ∀ v ∈ l, v.Kept x) tabs t n groups (.table t n groups :: l')) :
    Prescribed H tabs (l ++ .table t n groups :: l') :=
  h.prescribed.append ⟨fun _ _ _ e _ => by cases e; exact o.pins, h'.prescribed⟩
theorem Says.nil : Says H [] [] (fun _ => True) tabs := ⟨.nil, nofun, fun _ _ => nofun, fun _ _ _ => by simp, trivial⟩
theorem Says.append (h : Says H l names R tabs) (h' : Says (H.after l) l' names' R' tabs) :
    Says H (l ++ l') (names ++ names') (fun x => R x ∧ R' x) tabs := by
  refine ⟨List.filterMap_append ▸ h.names.append h'.names, List.forall_mem_append.2 ⟨h.laid, h'.laid⟩, fun x a => ?_, fun x a b => ?_, ?_⟩
  · rw [Known.after_append] at a; exact List.forall_mem_append.2 ⟨h.good x a.1, h'.good x a⟩
  · rw [List.forall_mem_append] at b ⊢; rw [← h.all x a b.1]
    exact and_congr_right fun c => h'.all x ⟨a, b.1, fun v m => (c v m).1⟩ b.2
  · simp only [List.forall_mem_append]
    exact (h.one.mono (fun x a => ⟨a.1, a.2.1⟩) (List.Subset.refl _)).append
      (h'.one.mono (fun x a => ⟨⟨a.1.1, a.1.2.1, a.2⟩, a.1.2.2⟩) (List.Subset.refl _))
theorem Says.mono (h : Says H l names R tabs) (s : ∀ x, H' x → H x) (p : names.Perm names') (r : ∀ x, H' x → (R x ↔ R' x))
    (u : tabs ⊆ tabs') : Says H' l names' R' tabs' := ⟨h.names.trans p, h.laid, fun x a => h.good x ⟨s x a.1, a.2⟩, fun x a b => (h.all x (s x a) b).trans (r x a),
    h.one.mono (fun x a => ⟨s x a.1, a.2⟩) u⟩
theorem Clamps.append {c c'} (h : Clamps l c) (h' : Clamps l' c') : Clamps (l ++ l') (c' ++ c) := by
  induction l generalizing c with
  | nil => cases h; simpa using h'
  | cons v l ih =>
    cases v <;> try first | exact ih h | exact h.elim
    obtain ⟨a, b, e, p, rfl⟩ := h; exact ⟨a, _, e, ih p, by simp⟩
theorem hold_all {l : List Rules} {W} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, fun h e ok =>
  ⟨List.forall_mem_flatMap.2 fun R m => (h R m e ok).zero, List.forall_mem_flatMap.2 fun R m => (h R m e ok).bits,
    List.forall_mem_flatMap.2 fun R m => (h R m e ok).within⟩⟩
end Readable.Direct
