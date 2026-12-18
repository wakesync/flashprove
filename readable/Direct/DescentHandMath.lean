-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A claim on one secret as a product of weights on groups of axes. -/
import Direct.DescentTerms
import Direct.TensorAlgebra
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open TermOf Finset
variable [Setting] {t p q : TermV} {θ : Tabs F} {A B : Axes} {η ξ : Axis → ℕ} {tidy : Bool}
theorem val_free_congr (r : InRange η) (h : ∀ v ∈ vars.V t, v.size ≠ 1 → (v ∈ A ↔ v ∈ B)) : t.val θ A η = t.val θ B η := by
  rw [val_eq (free := B)]
  exact val_eq_sumOn r (nodup_others.filter _) fun v k => mem_remove.trans (and_congr_right fun m => (h v m k).not.symm)
theorem value_zip (h : t.Good) (k : AllShown t.factors) (r : InRange η) : value.V t (A.zip (A.map η)) tidy = t.val θ A η := by
  rw [value_eq (θ := θ) (η := η) h k, List.map_fst_zip (by simp)]; · exact reads_val _ _ fun v m => assign_zip_map m.2
  rw [← List.map_prod_left_eq_zip]; exact List.forall_mem_map.2 fun v _ m => r v (h.pos v m).1
theorem head_val {c : ℚ} {a vs fs} (n : vs.Nodup) :
    val θ [] ⟨c, (a, vs) :: fs⟩ 0 = sumOn vs (fun η => val θ vs ⟨c, fs⟩ η * a.val θ (vs.map η)) 0 := by
  have sub v (m : v ∈ vs) : v ∈ vars.V (⟨c, (a, vs) :: fs⟩ : TermV) := mem_varsV.2 ⟨_, List.mem_cons_self, m⟩
  rw [val_eq_sumOn (A := vs ++ (vars.V ⟨c, (a, vs) :: fs⟩).removeAll vs) .zero
    (.filter _ (List.nodup_append.2 ⟨n, nodup_others, fun v k _ c e => (mem_remove.1 c).2 (e ▸ k)⟩)) fun v _ => by
      have := sub v; simp only [List.mem_append, mem_remove, List.not_mem_nil]; tauto, sumOn_append, ← val_eq]
  refine sumOn_congr .zero fun η r _ => ?_
  rw [val_coef, ← List.singleton_append, val_append r fun v _ m _ => by simpa [mem_variablesOf] using m,
    val_eq_sumOn (A := []) r .nil fun v _ => by simp [mem_varsV], val_coef (c := c), mul_assoc]
  simp [sumOn, prodVal_eq, mul_comm]
theorem parted_val {vs fs} {parts : List (Axes × List FactorV)} (h : Goods fs) (g : ∀ x ∈ parts, Goods x.2)
    (perm : ((parts.map (·.1)).flatten).Perm vs) (e : splits.V fs parts []) (r : InRange η) :
    val θ vs ⟨1, fs⟩ η = (parts.map fun x => val θ x.1 ⟨1, x.2⟩ η).prod := by
  rw [splits_val h g e (List.nil_subset _) r]
  refine congrArg _ (List.map_congr_left fun x m => val_free_congr r fun v k s => ?_)
  rw [← perm.mem_iff]; simp only [List.mem_flatten, List.mem_map]
  refine ⟨?_, fun k => ⟨_, ⟨x, m, rfl⟩, k⟩⟩
  rintro ⟨_, ⟨y, m', rfl⟩, k'⟩; by_contra no
  have := ((g x m).pos v k).1
  exact (@List.Pairwise.forall _ _ _ ⟨fun _ _ u v a b c d => u v a b d c⟩ (splits_apart e) _ m _ m' (by rintro rfl; exact no k')) v (by omega) nofun
    (List.mem_append_right _ k) (List.mem_append_left _ k')
theorem index_live (pos : 0 < volume A) (r : InRange η) : index (live A) η = index A η ∧ volume (live A) = volume A := by
  induction A with
  | nil => exact ⟨rfl, rfl⟩
  | cons a A ih =>
    rw [volume_cons] at pos; have ih := ih (Nat.pos_of_mul_pos_left pos); have := Nat.pos_of_mul_pos_right pos; have := r a this
    unfold live at ih ⊢; rw [List.filter_cons]; split
    · simp only [index, volume_cons, ih, and_self]
    · rename_i k; simp at k; simp only [index, volume_cons, ih, show η a = 0 by omega, show a.size = 1 by omega]; simp
theorem size_pos_of_volume (pos : 0 < volume A) : ∀ v ∈ A, 0 < v.size := fun v m =>
  Nat.pos_of_dvd_of_pos (List.dvd_prod (List.mem_map_of_mem m)) pos
theorem vector_at (h : t.Good) (k : AllShown t.factors) (n : A.Nodup) (pos : 0 < volume A) (r : InRange η) :
    vector.V t A (index A η) tidy = t.val θ A η := by
  unfold vector.V; extract_lets order s
  have perm : s.factors.Perm t.factors := List.sortBy_perm ..
  have g : s.Good := h.sub h.coef perm.subset
  have k : AllShown s.factors := fun f m => k f (perm.subset m)
  rw [show t.val θ A = s.val θ A from (val_perm perm).symm]
  have all : (overAll (sizes A) fun is => (if index A η = flat.V A is then 1 else 0) * value.V s (A.zip is) tidy) = s.val θ A η := by
    rw [overAll_sizes (η := η) n, sumOn_congr (g := fun ξ => if ∀ v ∈ A, ξ v = η v then s.val θ A ξ else 0) r fun ξ u _ => ?_,
      sumOn_single n η fun v m => r v (size_pos_of_volume pos v m)]
    · simp
    rw [value_zip (θ := θ) g k u, flat_map', boole_mul]
    exact if_congr ⟨fun e => index_inj u r pos e.symm, fun e => (index_congr e).symm⟩ rfl rfl
  have one := (index_live pos r).1
  rcases e : live A with _ | ⟨a, _ | _⟩; rotate_right
  iterate 2 exact all
  rw [← one, e, index_one]
  refine (value_zip (A := [a]) g k r).trans (val_free_congr r fun v m s => ?_)
  have := (g.pos v m).1; rw [← e]; simp [live]; omega
/-- A sum over axes under a weight is one over their index under its vector. -/
theorem sumOn_vector (h : t.Good) (k : AllShown t.factors) (n : A.Nodup) (pos : 0 < volume A) (r : InRange η) {f : (Axis → ℕ) → F} (g : ℕ → F)
    (e : ∀ ξ, InRange ξ → (∀ a ∉ A, ξ a = η a) → f ξ = t.val θ A ξ * g (index A ξ)) :
    sumOn A f η = ∑ i ∈ range (volume A), vector.V t A i tidy * g i :=
  sumOn_index n r fun ξ u x => by rw [e ξ u x, vector_at (θ := θ) h k n pos u]
theorem spread_vector (h : t.Good) (k : AllShown t.factors) (u : Unmasked A) (n : A.Nodup) (pos : 0 < volume A) :
    value.V (spread.V t A) [] false = ∑ i ∈ range (volume A), vector.V t A i false := by
  obtain ⟨a, b, c⟩ := spread_val (θ := 0) (η := 0) h u n
  simpa using ((value_eq a (b ▸ k) [] _ nofun).trans c).trans (sumOn_vector h k n pos .zero 1 fun _ _ _ => (mul_one _).symm)
theorem val_off (e : ∀ v ∉ B, η v = (ξ : Axis → ℕ) v) (d : A.Disjoint B) : t.val θ A η = t.val θ A ξ ∧ index A η = index A ξ :=
  ⟨reads_val _ _ fun v m => e v (d m.2), index_congr fun v m => e v (d m)⟩
/-- t x p, summed where the axes are live. -/
theorem times_live (h : t.Good) (g : p.Good) (b : Bare (Readable.bare A)) (f : Fitted A) (pos : ∀ v ∈ A, 0 < v.size) (n : (Readable.bare A).Nodup) :
    let x := confined.V (spread.V (times.V t p ((Readable.bare A).zip (Readable.bare A)) (unused.V t)) A) A (Readable.bare A)
    x.Good ∧ x.val θ [] 0 = sumOn (Readable.bare A) (fun η => ind (Alive (many A) η) * t.val θ (Readable.bare A) η * p.val θ (Readable.bare A) η) 0 := by
  have lt := unused_pos (t := t)
  obtain ⟨q, e⟩ := renamed_val (θ := θ) (free := Readable.bare A) (σ := fun v => if v ∈ Readable.bare A then v else { v with copy := v.copy + unused.V t }) g
    (fun v m => by split <;> exact ⟨rfl, (g.pos v m).2⟩) (fun v _ w _ e => by
      have := congrArg (·.copy) e; dsimp only at e this; split_ifs at e this with x y y
      exacts [e, by have := (b v x).1; dsimp only at *; omega, by have := (b w y).1; dsimp only at *; omega, by cases v; cases w; simpa using e])
    fun v _ => ⟨fun m => if_pos m, fun m => by_contra fun c => by rw [if_neg c] at m; have := (b _ m).1; dsimp only at this; omega⟩
  generalize k : times.V _ _ _ _ = u
  have all : u.Good ∧ ∀ η, InRange η → u.val θ (Readable.bare A) η = t.val θ (Readable.bare A) η * p.val θ (Readable.bare A) η := by
    simp only [← k, times.V, lookup_diagonal]
    refine ⟨(h.append q.goods).sub (den_times_ne h.coef g.coef) fun _ => id, fun η r => ?_⟩
    rw [val_coef, val_append r fun v _ x y => ?_, ← e, val_coef (c := t.coef), val_coef (c := (renamed.V _ _).coef),
      Rat.cast_mul_of_ne_zero h.coef g.coef]
    · exact mul_mul_mul_comm ..
    obtain ⟨w, -, rfl⟩ := mem_vars_renamed.1 y; have := copy_lt_unused (t := t) x
    split_ifs at this ⊢ with k; exacts [k, by dsimp only at this; omega]
  have s : u.lacks A ⊆ A := fun _ m => (mem_lacks.1 m).1
  have f₁ := (f.sub s).fitting fun v m => pos v (s m); have f₂ := f.fitting pos
  have g₁ := confined_good all.1 f₁
  obtain ⟨x, -, y⟩ := spread_val (θ := θ) (η := 0) (confined_good g₁ f₂) unmasked_bare n
  have : confined.V (spread.V u A) A (Readable.bare A) = spread.V (confined.V (confined.V u (u.lacks A) (Readable.bare (u.lacks A))) A (Readable.bare A)) (Readable.bare A) := by
    rw [spread_confined n, spread_is unmasked_bare, spread_is unmasked_bare]
    refine congrArg (fun l => TermOf.mk (u.coef * volume l) _) (List.filter_congr fun v _ => ?_)
    simp only [List.elem_eq_mem, Bool.not_inj_iff, decide_eq_decide]
    refine ⟨fun c => confined_vars.2 (.inl c), fun c => (confined_vars.1 c).elim id fun ⟨w, i, j⟩ => confined_vars.2 (or_iff_not_imp_left.2 fun c => ⟨w, ?_, j⟩)⟩
    rw [zip_bare] at i ⊢; obtain ⟨_, z, ⟨⟩⟩ := List.mem_map.1 i; exact List.mem_map_of_mem (mem_lacks.2 ⟨z, c⟩)
  rw [this]; refine ⟨x, y.trans (sumOn_congr .zero fun η r _ => ?_)⟩
  rw [confined_val g₁ f₂ fun _ => id, confined_val all.1 f₁ (by exact List.map_subset _ s), opened_false, opened_false, all.2 η r, ← mul_assoc, ← ind_and,
    and_iff_left_of_imp (·.sub (List.filter_subset _ s)), mul_assoc]
/-- The cards have equal shares of the rows. -/
theorem weights_sum {rows lines line : Axes} {c n} (hp : p.Good ∧ AllShown p.factors) (hq : q.Good ∧ AllShown q.factors) (T : ℕ → F)
    (nd : (rows ++ lines ++ line).Nodup) (pos : 0 < volume (rows ++ lines ++ line)) (share : volume rows = c * n) :
    sumOn (rows ++ lines ++ line) (fun η => p.val θ (rows ++ lines) η * q.val θ line η * T (index (rows ++ lines ++ line) η)) 0 =
    ∑ card ∈ range c, ∑ i ∈ range (n * volume lines), ∑ j ∈ range (volume line), (∑ row ∈ range n, overAll (sizes (rows ++ lines)) fun is =>
      ((if n * card + row = flat.V rows is then 1 else 0) * if i = volume lines * row + flat.V lines (is.drop rows.length) then 1 else 0) *
        value.V p ((rows ++ lines).zip is) true) * vector.V q line j true * T (volume line * (n * volume lines * card + i) + j) := by
  obtain ⟨n₁, n₂, d⟩ := List.nodup_append'.1 nd
  simp only [volume_append, CanonicallyOrderedAdd.mul_pos] at pos
  simp only [mul_assoc (Finset.sum _ _), ← mul_sum, overAll_sizes (η := 0) n₁]
  have right (f : (Axis → ℕ) → F) x : sumOn (rows ++ lines) f 0 * x = sumOn (rows ++ lines) (f · * x) 0 := by simp only [mul_comm _ x, sumOn_smul]
  simp only [← sumOn_sum, right]
  rw [sumOn_append]; refine sumOn_congr .zero fun ξ r _ => ?_
  simp only [value_zip (θ := θ) hp.1 hp.2 r]
  rw [sumOn_vector (θ := θ) (tidy := true) hq.1 hq.2 n₂ pos.2 r (fun j => p.val θ (rows ++ lines) ξ * T (volume line * index (rows ++ lines) ξ + j))
    fun ζ _ e => by rw [index_append, (val_off e d).1, (val_off (t := p) (θ := θ) e d).2]; ring]
  have a := index_lt r pos.1.1; have b := index_lt r pos.1.2
  simp only [List.map_append, flat_map, List.drop_left' (List.length_map ..), flat_map', index_append]
  rw [← sum_split (share ▸ a) fun _ _ => Finset.sum _ _]
  refine sum_congr rfl fun card _ => ?_
  simp only [sum_mul (range n)]; rw [sum_comm]
  refine sum_congr rfl fun row m => ?_
  rw [sum_eq_single_of_mem (s := range (n * _)) (volume lines * row + index lines ξ) (mem_range.2 (by have := mem_range.1 m; nlinarith)) fun _ _ ne => by simp [ne]]
  by_cases e : index rows ξ = n * card + row; swap; · simp [e, Ne.symm e]
  simp only [e, if_true, one_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring_nf
/-- How a claim reads row values. -/
def readRow (g : Grid.V) (z : Values) (card j1 : ℕ) (is : List ℕ) (plane : ℕ) : F :=
  if g.table.slots = volume g.slots then z [card, j1, flat.V g.j2 is, g.table.width * flat.V g.slots (is.drop g.j2.length) + plane]
  else if g.table.J1 < volume g.j1 then ∑ slot ∈ range g.table.slots, ∑ run ∈ range g.table.J1,
    (if j1 = g.table.J1 * slot + run then 1 else 0) * z [card, run, 0, g.table.width * slot + plane]
  else ∑ j2 ∈ range g.table.J2, ∑ slot ∈ range g.table.slots,
    (if flat.V (g.j2 ++ g.slots) is = g.table.slots * j2 + slot then 1 else 0) * z [card, j1, j2, g.table.width * slot + plane]
def cellAt (g : Grid.V) (θ : Tabs F) (card j1 inner plane a lane : ℕ) : F :=
  θ g.table.id [card, if g.Abreast then j1 % g.table.J1 else j1, a, (if g.Abreast then g.table.width * (j1 / g.table.J1)
    else Table.rows.V g.table * (inner / g.table.slots) + g.table.width * (inner % g.table.slots)) + plane, lane]
variable {g : Grid.V}
theorem bit_eq (k) : g.bit θ ((Grid.axes.V g).map η) k =
    cellAt g θ (η g.card) (index g.j1 η) (index (g.j2 ++ g.slots) η) k (index g.along η) (index g.lanes η) := by
  have e := flat_map (A := g.j2 ++ g.slots) (η := η) (g.lanes.map η)
  simp only [List.map_append, List.append_assoc] at e
  simp [cellAt, Grid.V.bit, Grid.axes.V, Grid.place.V, flat_map, flat_map', add_comm 1, add_right_comm _ 1, ← List.drop_drop, e]
theorem readRow_read {c k w} (fit : Grid.fits.V g c) (pos : 0 < volume (g.card :: g.j1 ++ g.j2 ++ g.slots)) (r : InRange η) (lt : k < g.table.width) :
    readRow g (g.table.slab.read c w θ) (η g.card) (index g.j1 η) ((g.j2 ++ g.slots).map η) k = ∑ a ∈ range (volume g.along),
      ∑ lane ∈ range (volume g.lanes), w a lane * cellAt g θ (η g.card) (index g.j1 η) (index (g.j2 ++ g.slots) η) k a lane := by
  obtain ⟨rfl, hA, h32, rows, all, cut⟩ := of_decide_eq_true fit
  simp only [volume_append, volume_cons, CanonicallyOrderedAdd.mul_pos, Table.chunks.V] at pos all
  obtain ⟨⟨⟨p₀, p₁⟩, p₂⟩, p₃⟩ := pos
  have a := index_lt r p₁; have b := index_lt (A := g.j2 ++ g.slots) r (by rw [volume_append]; positivity)
  have : 0 < g.table.J1 * g.table.J2 * g.table.slots := by rw [← all]; positivity
  simp only [CanonicallyOrderedAdd.mul_pos] at this
  have read j1 j2 s (x : j1 < g.table.J1) (y : j2 < g.table.J2) (z : s < g.table.slots) : g.table.slab.read g.card.size w θ
      [η g.card, j1, j2, g.table.width * s + k] = ∑ a ∈ range (volume g.along), ∑ lane ∈ range (volume g.lanes),
        w a lane * θ g.table.id [η g.card, j1, a, Table.rows.V g.table * j2 + g.table.width * s + k, lane] := by
    have : g.table.width * s + k < Table.rows.V g.table := by nlinarith
    simp [Slab.read, Table.V.slab, Slab.entry, r _ p₀, x, y, this, hA, h32, add_assoc]
  have plain (n : ¬g.Abreast) : volume g.j1 = g.table.J1 ∧ index (g.j2 ++ g.slots) η < g.table.J2 * g.table.slots := by
    have e : volume g.j1 = g.table.J1 := cut.elim id fun c => (not_lt.1 fun x => n ⟨c.2.symm, x⟩).antisymm (c.1 ▸ Nat.le_mul_of_pos_right _ this.2)
    rw [e, mul_assoc, mul_assoc, ← volume_append] at all; exact ⟨e, Nat.eq_of_mul_eq_mul_left this.1.1 all ▸ b⟩
  have fin (n : ¬g.Abreast) := read _ _ _ ((plain n).1 ▸ a) ((Nat.div_lt_iff_lt_mul this.2).2 (plain n).2) (Nat.mod_lt (index (g.j2 ++ g.slots) η) this.2)
  unfold readRow cellAt; by_cases n : g.Abreast
  · have e := (cut.resolve_left n.2.ne').1; rw [e, mul_comm] at a
    rw [if_neg n.1, if_pos n.2, sum_split a, read _ _ _ (Nat.mod_lt _ this.1.1) this.1.2 ((Nat.div_lt_iff_lt_mul this.1.1).2 a)]; simp [n]
  simp only [if_neg n, ← fin n]; split
  · rename_i e; have := index_lt r p₃
    simp [flat_map, flat_map', index_append, e, Nat.mul_add_div p₃, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
  · rw [if_neg (plain n).1.not_gt, flat_map', sum_split (plain n).2]
/-- A claim on a form is one on row values, and a constant. -/
theorem form_sum {u u' : TermV} {c planes} {coef : ℕ → ℕ → F} {const : ℕ → F} (hu : u.Good ∧ AllShown u.factors)
    (hu' : u'.Good ∧ AllShown u'.factors) (same : ∀ A η, InRange η → u'.val θ A η = u.val θ A η) (hp : p.Good ∧ AllShown p.factors)
    (hq : q.Good ∧ AllShown q.factors) (fit : Grid.fits.V g c) (le : planes ≤ g.table.width) {R} (hR : R = g.card :: g.j1 ++ g.j2 ++ g.slots)
    (nd : (R ++ (g.along ++ g.lanes)).Nodup) (pos : 0 < volume (R ++ (g.along ++ g.lanes))) (bare : Unmasked (g.along ++ g.lanes)) :
    sumOn (R ++ (g.along ++ g.lanes)) (fun η => u.val θ R η * (p.val θ g.along η * q.val θ g.lanes η) *
      (const (index g.j1 η) + ∑ k ∈ range planes, coef (index g.j1 η) k * g.bit θ ((Grid.axes.V g).map η) k)) 0 =
    (overAll (sizes R) fun is => value.V u (R.zip is) false * const (flat.V g.j1 is.tail)) * value.V (spread.V p g.along) [] false *
      value.V (spread.V q g.lanes) [] false + overAll (sizes R) fun is => value.V u' (R.zip is) true * ∑ k ∈ range planes, coef (flat.V g.j1 is.tail) k *
        readRow g (g.table.slab.read c (vector.V p g.along · false * vector.V q g.lanes · false) θ) is.head! (flat.V g.j1 is.tail) (is.drop (g.j1.length + 1)) k := by
  obtain ⟨n₁, n₂, d⟩ := List.nodup_append'.1 nd; obtain ⟨n₂, n₃, d'⟩ := List.nodup_append'.1 n₂
  rw [List.disjoint_append_right] at d
  simp only [volume_append, CanonicallyOrderedAdd.mul_pos] at pos
  rw [spread_vector hp.1 hp.2 (fun v m => bare v (by simp [m])) n₂ pos.2.1, spread_vector hq.1 hq.2 (fun v m => bare v (by simp [m])) n₃ pos.2.2,
    mul_assoc, mul_comm]
  simp only [overAll_sizes (η := 0) n₁, ← sumOn_smul, ← sumOn_add, bit_eq]
  rw [sumOn_append]; refine sumOn_congr .zero fun ξ r _ => ?_
  rw [value_zip (θ := θ) hu.1 hu.2 r, value_zip (θ := θ) hu'.1 hu'.2 r, same _ _ r]
  have off {ζ ζ' : Axis → ℕ} {B} (e : ∀ v ∉ B, ζ v = ζ' v) (d : R.Disjoint B) : u.val θ R ζ = u.val θ R ζ' ∧ ζ g.card = ζ' g.card ∧ index g.j1 ζ = index g.j1 ζ' ∧
      index (g.j2 ++ g.slots) ζ = index (g.j2 ++ g.slots) ζ' := ⟨(val_off e d).1, e _ (d (by simp [hR])),
    index_congr fun v m => e v (d (by simp [hR, m])), index_congr fun v m => e v (d (by have := List.mem_append.1 m; simp [hR, this]))⟩
  let K a l := u.val θ R ξ * (const (index g.j1 ξ) + ∑ k ∈ range planes,
    coef (index g.j1 ξ) k * cellAt g θ (ξ g.card) (index g.j1 ξ) (index (g.j2 ++ g.slots) ξ) k a l)
  rw [sumOn_append, sumOn_vector (θ := θ) (tidy := false) hp.1 hp.2 n₂ pos.2.1 r
    (fun a => ∑ l ∈ range (volume g.lanes), vector.V q g.lanes l false * K a l) fun ζ r' e => ?_]
  · have : (R.map ξ).head! = ξ g.card ∧ flat.V g.j1 (R.map ξ).tail = index g.j1 ξ ∧ (R.map ξ).drop (g.j1.length + 1) = (g.j2 ++ g.slots).map ξ := by
      simp [hR, flat_map]
    rw [this.1, this.2.1, this.2.2, sum_congr (s₁ := range planes) rfl fun k m => by rw [readRow_read fit (hR ▸ pos.1) r ((mem_range.1 m).trans_le le)]]
    simp only [K, mul_add, sum_add_distrib, mul_sum, sum_mul]
    congr 1
    · rw [sum_comm]; simp only [mul_assoc]
    · rw [sum_comm (s := range planes)]; refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm (s := range planes)]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [sumOn_vector (θ := θ) (tidy := false) hq.1 hq.2 n₃ pos.2.2 r' (fun l => p.val θ g.along ζ * K (index g.along ζ) l) fun ζ' _ e' => by
      simp only [K, off e' d.2, off e d.1, val_off (t := p) (θ := θ) e' d']; ring, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
end Readable.Direct
