-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables of state space blocks, with their rules. -/
import Direct.MenuMambaGeo
import Direct.MenuCut
import Direct.MenuSilu
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Function Readable.Direct.Super
open KL.Super.Hybrid (head)
open Nemotron (tok cell)
variable [Setting] {K : Masks} {Z : Zone} {x : Both} {D E : Dict} {t : Grid.V} {c : Spec.Cell} {g : List Axes} {p : Part.V} {R R' P P' O : Rules}
  {H T post : Known} {l l₀ l' : Log} {names names' inner : List Nm} {tabs : List Tab} {w sp f k : ℕ}
theorem form_congr {a b : ℕ → ℚ} {u} (h : ∀ p < t.table.width, a p = b p) : Grid.form.V t a u = Grid.form.V t b u := by
  unfold Grid.form.V; rw [List.map_congr_left fun p m => congrArg (p, ·) (h p (List.mem_range.1 m))]
theorem coef_form {a : ℕ → ℚ} {u n p} : Form.coef ⟨((List.range n).map fun p => (p, a p)).filter (·.2 ≠ 0), u⟩ p = if p < n then a p else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Form.coef, List.range_succ, List.map_append, List.filter_append, List.lookup_append] at ih ⊢
    by_cases c : p = n
    · subst c; rw [List.lookup_eq_none_iff.2 (by simp +contextual [ne_of_gt])]; by_cases z : a p = 0 <;> simp [z]
    · rw [show List.lookup p (List.filter _ (List.map _ [n])) = none from List.lookup_eq_none_iff.2 (by simp [c]), Option.or_none, ih]; simp only [Nat.lt_succ_iff_lt_or_eq, c, or_false]
theorem form_add {a b : ℕ → ℚ} {u v} : Grid.form.V t a u + Grid.form.V t b v = Grid.form.V t (fun p => a p + b p) (u + v) := by
  rw [show _ + _ = Tensor.add.V _ _ from rfl, Tensor.add.V, form?_form, form?_form, number?_form form?_form, number?_form form?_form]
  simp only [axes_of_form form?_form, beq_self_eq_true, Bool.and_self, Option.map]; exact form_congr fun p h => by simp only [coef_form, if_pos h]
theorem number_form {a : ℕ → ℚ} {u v} : Tensor.number.V v * Grid.form.V t a u = Grid.form.V t (v * a ·) (v * u) := by
  have no : Tensor.form?.V (Tensor.number.V v) = none := by unfold Tensor.number.V; split <;> rfl
  rw [show _ * _ = Tensor.mul.V _ _ from rfl, Tensor.mul.V, form?_form, no, number?_form form?_form, number?_number]
  exact form_congr fun p h => by simp only [coef_form, if_pos h]
theorem two_pow : (2 ^ k : Tensor.V) = Tensor.number.V (2 ^ k) := by
  induction k with
  | zero => exact congrArg Tensor.number.V (by simp)
  | succ k ih =>
    rw [show (2 ^ (k + 1) : Tensor.V) = 2 ^ k * Tensor.number.V 2 by
      show List.foldl _ _ _ = _; rw [List.replicate_succ', List.foldl_append]; rfl, ih, pow_succ]
    simp only [Tensor.number.V, if_neg (show (2 : ℚ) ^ k ≠ 0 by positivity), if_neg (show (2 : ℚ) ^ k * 2 ≠ 0 by positivity), if_neg (two_ne_zero (α := ℚ))]
    show (⟨[], [⟨_ * _, _⟩]⟩ : Tensor.V) = _; rfl
/-- A number with a further bit in another plane. -/
theorem from_deep (h : 32 ≤ f ∧ k ≤ 1 ∧ f + k ≤ t.table.width) :
    Tensor.from.V (t.run 0 32 + 2 ^ 32 * t.run f k) 4 = t.run 4 28 + 2 ^ 28 * t.run f k := by
  have e a b (s : a + b = 32) : t.run a b + 2 ^ b * t.run f k = Grid.number.V t (List.range' a b ++ List.range' f k) := by
    simp only [Grid.V.run, Grid.number.V, two_pow, number_form, form_add, mul_zero, add_zero]
    refine form_congr fun p _ => ?_
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.2.1; · simp
    by_cases c : p = f
    · have : f ∉ List.range' a b := by simp; omega
      simp [c, this, List.idxOf_append]
    · by_cases d : p ∈ List.range' a b <;> simp [c, d, List.idxOf_append, -List.mem_range'_1]
  have s : ((List.range t.table.width).filter (· ∈ List.range' 0 32 ++ List.range' f k)) = List.range' 0 32 ++ List.range' f k :=
    List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a b.asymm) (List.pairwise_lt_range.filter _)
      (List.pairwise_append.2 ⟨List.pairwise_lt_range', List.pairwise_lt_range', by simp; omega⟩)
      ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_append.2 ⟨List.nodup_range', List.nodup_range', by simp; omega⟩)).2 (by simp; omega))
  rw [e 0 32 rfl, e 4 28 rfl, Tensor.from.V, Tensor.slice.V, Tensor.bits.V,
    show Tensor.form?.V (Grid.number.V t (List.range' 0 32 ++ List.range' f k)) = _ from form?_form]
  simp only [Option.get!_some, List.length_map, List.length_range, List.filter_map, List.map_map, comp_def, List.map_id']
  rw [List.filter_congr (q := (· ∈ List.range' 0 32 ++ List.range' f k)) (by simp [-List.mem_append]), s, List.take_length]; rfl
section
open KL.Super KL.Super.MambaRules
variable {E : Doubling} {Q : Nemotron.Pieces} {v : ℕ → ℤ} {u : ℤ}
@[simp] theorem sums_pick : K.sums (Q.pick c f v) = Q.pick c f v := by simp [Nemotron.Pieces.pick]
@[simp] theorem sums_value : K.sums (Q.value c f) = Q.value c f := by simp [Nemotron.Pieces.value]
@[simp] theorem sums_octave : K.sums (E.octave c f) = E.octave c f := sums_value
@[simp] theorem sums_byOctave : K.sums (E.byOctave c f v) = E.byOctave c f v := sums_pick
@[simp] theorem sums_under : K.sums (E.under c f u) = E.under c f u := sums_byOctave
@[simp] theorem sums_inside : K.sums (E.inside c f) = E.inside c f := by simp [Doubling.inside]
@[simp] theorem sums_argument : K.sums (E.argument c f) = E.argument c f := by simp [Doubling.argument]
@[simp] theorem sums_out : K.sums (E.out c f) = E.out c f := by simp [Doubling.out]
@[simp] theorem sums_lower {L : Lower} : K.sums (L.out c f) = L.out c f := by simp [Lower.out]
@[simp] theorem sums_curve {C : Curve} : K.sums (C.out c f) = C.out c f := by simp [Curve.out]
@[simp] theorem sums_coming : K.sums (coming c k) = coming c k := sums_pick
@[simp] theorem sums_total : K.sums (MambaRules.total c k) = MambaRules.total c k := by simp [MambaRules.total]
@[simp] theorem sums_carried : K.sums (carried c k) = carried c k := by simp [carried]
@[simp] theorem sums_age : K.sums (age k c) = age k c := by simp [age]
@[simp] theorem sums_length : K.sums (length k c) = length k c := by simp [length]
end
variable [Booked]
/-- Rules under K, and what an honest prover keeps. -/
def Told (K : Masks) (R P : Rules) : Known := fun x => Dimmed K x R ∧ (x.honest → P.Hold x.W)
theorem told_iff : Told K R P x ↔ ((∀ z ∈ R.zero, x.Zero (K.rule z)) ∧ (∀ q ∈ R.bits, x.Bits q ∧ Both.Dim K x q) ∧ ∀ q ∈ R.within, x.Within q) ∧
    (x.honest → (∀ z ∈ P.zero, x.Zero z) ∧ (∀ q ∈ P.bits, x.Bits q) ∧ ∀ q ∈ P.within, x.Within q) := by rw [Told, masked_iff, x.hold_iff]
theorem told_append : Told K R P x ∧ Told K R' P' x ↔ Told K (R ++ R') (P ++ P') x := by simp only [told_iff, rules_append, List.forall_mem_append]; tauto
theorem told_same (r : Super.Same R R') (r' : Super.Same P P') : Told K R P x ↔ Told K R' P' x := by simp only [told_iff, r.1, r.2.1, r.2.2, r'.1, r'.2.1, r'.2.2]
open Lean.Parser.Tactic in
/-- The same rules, in another order. -/
macro "alike" "[" l:simpLemma,* "]" : tactic => `(tactic| (simp only [Super.Same, rules_append, List.mem_append, List.mem_cons, List.not_mem_nil, List.append_nil,
  List.nil_append, or_false, false_or, Nemotron.prescribed, Nemotron.laid, if_true, if_false, Nat.reduceAdd, OfNat.ofNat_ne_zero, one_ne_zero, Rules.all, List.map,
  List.flatMap_cons, List.flatMap_nil, List.cons_append, add_zero, Bool.false_eq_true, or_assoc, and_self, implies_true, and_true, true_and, $l,*] <;>
  (repeat' with_reducible apply And.intro) <;> (intro _; constructor) <;> (intro m; revert m; simp +contextual only [or_imp, eq_self, true_or, or_true, implies_true, and_self])))
/-- The log plans no stage, and tells T. -/
def Spoken (H : Known) (l : Log) (names : List Nm) (T : Known) (tabs : List Tab) (post : Known) : Prop := (∀ v ∈ l, v.Inside) ∧ Tells H l names T tabs post
namespace Spoken
variable {H' T' post' : Known}
theorem nil (h : ∀ x, H x → post x) : Spoken H [] [] (Told K {} {}) tabs post := ⟨nofun, (Tells.nil h).mono (fun _ => id) .rfl (by simp [told_iff]) fun _ => id⟩
theorem append (h : Spoken H' l names T tabs post) (s : ∀ x, H x → H' x) (h' : Spoken (fun x => H x ∧ post x) l' names' T' tabs post') :
    Spoken H (l ++ l') (names ++ names') (fun x => T x ∧ T' x) tabs post' := ⟨List.forall_mem_append.2 ⟨h.1, h'.1⟩, h.2.append s (fun _ => id) h'.2⟩
theorem mono (h : Spoken H l names T tabs post) (s : ∀ x, H' x → H x) (e : names.Perm names') (r : ∀ x, T x ↔ T' x) : Spoken H' l names' T' tabs post :=
  ⟨h.1, h.2.mono s e (fun x _ => r x) fun _ => id⟩
theorem then' (h : Spoken H l names T tabs post) (s : ∀ x, H x → post x → post' x) : Spoken H l names T tabs post' := ⟨h.1, h.2.1, fun x k => s x k.1 (h.2.2 x k)⟩
theorem of {S : Berth K Z D t c g} (h : Tends S H l names R P post) (no : R.bits = [] := by rfl) : Spoken (fun x => S.Has x ∧ H x) l names (Told K R P) tabs post :=
  ⟨h.calm, h.tells.mono (fun _ => id) .rfl (fun _ _ => by simp [known_iff, told_iff, no]) fun _ => id⟩
end Spoken
/-- What a table's name gives. -/
def Laid (S : Berth K Z D t c g) (x : Both) : Prop := (Spread x c.table g t ∧ Unlit x c.table g t) ∧ S.Has x
/-- The table's tab follows from its own constraints in l. -/
def Pinned (S : Berth K Z D t c g) (H : Known) (w sp : ℕ) (tabs : List Tab) (l : Log) : Prop := ∃ O : Rules, ∃ inner R, K.tab ⟨c, w + sp, inner, R⟩ ∈ tabs ∧
  Super.Same R (Nemotron.laid c w sp O.zero O.within) ∧ O.bits = [] ∧ (∀ z ∈ O.zero, z.free ⊆ Spec.varsOf c.ixs) ∧ ∀ x, H x → (∀ u ∈ l, u.Given x) → S.Has x →
    (∀ v ∈ l, ∀ n ∈ v.name, n ∈ inner ∨ v.Apart t → v.Kept x) → ∀ η e, Match D η e → Z.In D η → (∀ v ∈ l, v.owner = t.table.id → v.At x η) →
      Rules.At { O with zero := O.zero.map K.sums } x.W e
theorem Pinned.two {S : Berth K Z D t c g} {H₁ H₂ l₁ l₂ O' post'} (T : Tends S H₁ l₁ names O P post) (T' : Tends S H₂ l₂ names' O' P' post') (u : t.table.hashed = false)
    {q : Tab} (m : K.tab q ∈ tabs) (e : q.cell = c ∧ q.width = w + sp) (r : Super.Same q.own (Nemotron.laid c w sp (O.zero ++ O'.zero) (O.within ++ O'.within)))
    (h : ∀ x, H x → (∀ u ∈ l, u.Given x) → S.Has x → H₁ x ∧ (post x → H₂ x)) (sub : l₁ ⊆ l ∧ l₂ ⊆ l := by simp) (s : names ⊆ q.inner ∧ names' ⊆ q.inner := by simp)
    (no : O.bits ++ O'.bits = [] := by rfl) : Pinned S H w sp tabs l := by
  obtain ⟨_, _, inner, R⟩ := q; obtain ⟨rfl, rfl⟩ := e
  refine ⟨O ++ O', inner, R, m, r, no, List.forall_mem_append.2 ⟨T.free, T'.free⟩, fun x a b y c η e j o k => ?_⟩
  have p := T.pin u sub.1 s.1 y (h x a b y).1 c j o k; have q := (T'.pin u sub.2 s.2 y ((h x a b y).2 p.1) c j o k).2
  exact ⟨by simpa only [rules_append, List.map_append, List.forall_mem_append] using ⟨p.2.1, q.1⟩, List.forall_mem_append.2 ⟨p.2.2, q.2⟩, List.forall_mem_append.2 ⟨p.2.3, q.3⟩⟩
/-- **A table**, whose own constraints stand somewhere in l. -/
theorem opened (L : Lies p c.table g w sp l₀) (S : Berth K Z D p.grid c g) (width : p.grid.table.width = w + sp ∧ 0 < w) (f : ∀ x, H x → Fit' K Z x D)
    (h : Spoken (fun x => H x ∧ Laid S x) l names T tabs post) (one : p.grid.table.hashed = false → Pinned S H w sp tabs l) :
    Spoken H (l₀ ++ l) (c.table :: names) (fun x => Told K (Nemotron.laid c w sp []) {} x ∧ T x) tabs post := by
  obtain ⟨l', rfl, s⟩ := L
  replace s := s K Z D c S fun _ => True
  have sub : l ⊆ .table p.grid c.table g :: (l' ++ l) := fun _ j => .tail _ (List.mem_append_right _ j)
  refine ⟨List.forall_mem_cons.2 ⟨trivial, List.forall_mem_append.2 ⟨s.calm, h.1⟩⟩, (S.table (w := w + sp) ⟨width.1, by omega⟩ f (s.ahead (fun x k => ⟨k.2.2, trivial⟩)
    (h.2.mono (fun x k => ⟨k.1.1, k.1.2⟩) .rfl (fun _ _ => .rfl) fun _ => id)) fun u => ?_).mono (fun _ => id) .rfl (fun x _ => ?_) fun _ => id⟩
  · obtain ⟨O, inner, R, m, r, no, free, k⟩ := one u
    refine S.pins m ⟨rfl, width.1.symm⟩ (spareRules c w sp ++ O) ⟨fun z => by simpa [Nemotron.laid, spareRules] using r.1 z, fun z => by simpa [Nemotron.laid, spareRules, no] using r.2.1 z,
      fun z => by simpa [Nemotron.laid, spareRules] using r.2.2 z⟩ (List.forall_mem_append.2 ⟨s.free, free⟩) f fun x a b y c η e m i o => ?_
    have p := (s.pin u (fun _ j => .tail _ (List.mem_append_left _ j)) (List.nil_subset _) y trivial c m i o).2
    have q := k x a (fun v j => b v (sub j)) y (fun v j => c v (sub j)) η e m i fun v j => o v (sub j)
    exact ⟨by simpa only [rules_append, List.map_append, List.forall_mem_append] using ⟨p.1, q.1⟩, List.forall_mem_append.2 ⟨p.2, q.2⟩, List.forall_mem_append.2 ⟨p.3, q.3⟩⟩
  · simp only [known_iff, told_iff, Nemotron.laid, spareRules]; simp; tauto
/-- The same, if they follow at once. -/
theorem tended {S : Berth K Z D p.grid c g} {H'} (L : Lies p c.table g w sp l₀) (h : Tends S H' l names O P post) (width : p.grid.table.width = w + sp ∧ 0 < w)
    (f : ∀ x, H x → Fit' K Z x D ∧ (S.Has x → H' x)) (r : Super.Same R (Nemotron.laid c w sp O.zero O.within)) (one : p.grid.table.hashed = false → ∃ q, K.tab q ∈ tabs ∧ q = ⟨c, w + sp, q.inner, R⟩ ∧ names ⊆ q.inner)
    (no : O.bits = [] := by rfl) : Spoken H (l₀ ++ l) (c.table :: names) (Told K R P) tabs fun x => Laid S x ∧ post x :=
  (opened L S width (fun x k => (f x k).1) (((Spoken.of h no).mono (fun x k => ⟨k.2.2, (f x k.1).2 k.2.2⟩) .rfl fun _ => .rfl).then' fun _ k q => ⟨k.2, q⟩) fun u =>
    let ⟨q, m, e, s⟩ := one u
    ⟨O, q.inner, R, e ▸ m, r, no, h.free, fun x a _ y c η e m i o => (h.pin u (List.Subset.refl _) s y ((f x a).2 y) c m i o).2⟩).mono (fun _ => id) .rfl fun x =>
    told_append.trans (told_same ⟨fun z => by simpa [Nemotron.laid] using (r.1 z).symm, fun z => by simpa [Nemotron.laid, no] using (r.2.1 z).symm, fun z => by simpa [Nemotron.laid] using (r.2.2 z).symm⟩
      (by same_rules []))

/-! ## Masks, and free variables -/
def keptKeys : List String := ["x/silu", "bc/silu", "bc/shifted", "steps/weights", "gate/y", "gate/silu", "gate/sums", "gate/squares", "gate/normed"].map ("mamba/" ++ ·)
def tableKeys : List String := (["x/table", "bc/words", "bc/table", "steps/step_words", "steps/weight_words", "steps/gain_words", "steps/state", "steps/marks"] ++
  ["table", "lengths", "length", "root", "factor", "multipliers"].map ("gate/" ++ ·)).map ("mamba/" ++ ·)
/-- Masks as state space blocks have them. -/
class Kit (K : Masks) : Prop where
  (lacks : K.Lacks [0, 1, 2, 3, 7, 10, 11, 12, 14, 29, 33, 67]) (closed : K.switch.free = [])
  (kept : ∀ j, ∀ k ∈ keptKeys, K.stored (cell j k)) (plain : ∀ j, ∀ k ∈ tableKeys, ¬K.stored (cell j k))
theorem Kit.plainly [h : Kit K] : Plainly' K := ⟨fun q m c => h.lacks q m (by simp at c ⊢; omega), h.closed⟩
theorem Kit.toks [h : Kit K] : K.Lacks [0, 1, 2, 3] := fun q m c => h.lacks q m (by simp at c ⊢; omega)
theorem stores [h : Kit K] (j k) (m : k ∈ keptKeys := by decide +kernel) : K.stored (cell j k) := h.kept j k m
variable [M : Outline] [Bd : Hybrid.Bounds] [Super.Hybrid.Shape] [S : Scene] [Classy S.B] [G : Geo]
abbrev tv (fs : List Var) : List Var := Spec.varsOf (tok S.B (S.g :: fs))
/-- The variables of what is handed in. -/
class Closed : Prop where
  w : ∀ key fs, (S.w key fs).free ⊆ tv fs
  sums : S.x.free ⊆ tv [head, Nemotron.Axis.channel] ∧ S.z.free ⊆ tv [head, Nemotron.Axis.channel] ∧
    S.bc.free ⊆ tv [Nemotron.Axis.side, Nemotron.Axis.state] ∧ S.step.free ⊆ tv [head]
  behind : S.back.free ⊆ S.keys ++ tv [] ∧ S.opening.free ⊆ tv [] ∧ S.numbered.free ⊆ tv []
  windows : S.past.free ⊆ S.keys ++ tv [] ∧ ∀ k, (S.ahead k).free ⊆ S.keys ++ tv [head]
@[simp] theorem sums_deep : K.sums (S.deep c k) = S.deep c k := by unfold Scene.deep; split <;> simp
@[simp] theorem sums_exponent {i} : K.sums (S.exponent i k) = S.exponent i k := sums_pick
@[simp] theorem sums_fall {L} : K.sums (S.out L c k) = S.out L c k := by unfold Scene.out; split <;> simp
@[irreducible] def Among (v : Var) (z : Spec.Ex) : Prop := v ∈ z.free
theorem among {z : Spec.Ex} {l v} (h : z.free ⊆ l) : v ∈ z.free ↔ Among v z ∧ v ∈ l := by unfold Among; exact (and_iff_left_of_imp (h ·)).symm
namespace Closed
variable [C : Closed] {v : Var}
theorem w' {key fs} : v ∈ (S.w key fs).free ↔ Among v (S.w key fs) ∧ v ∈ tv fs := among (C.w key fs)
theorem x' : v ∈ S.x.free ↔ Among v S.x ∧ v ∈ tv [head, Nemotron.Axis.channel] := among C.sums.1
theorem z' : v ∈ S.z.free ↔ Among v S.z ∧ v ∈ tv [head, Nemotron.Axis.channel] := among C.sums.2.1
theorem bc' : v ∈ S.bc.free ↔ Among v S.bc ∧ v ∈ tv [Nemotron.Axis.side, Nemotron.Axis.state] := among C.sums.2.2.1
theorem step' : v ∈ S.step.free ↔ Among v S.step ∧ v ∈ tv [head] := among C.sums.2.2.2
theorem back' : v ∈ S.back.free ↔ Among v S.back ∧ v ∈ S.keys ++ tv [] := among C.behind.1
theorem opening' : v ∈ S.opening.free ↔ Among v S.opening ∧ v ∈ tv [] := among C.behind.2.1
theorem numbered' : v ∈ S.numbered.free ↔ Among v S.numbered ∧ v ∈ tv [] := among C.behind.2.2
theorem past' : v ∈ S.past.free ↔ Among v S.past ∧ v ∈ S.keys ++ tv [] := among C.windows.1
theorem ahead' {k} : v ∈ (S.ahead k).free ↔ Among v (S.ahead k) ∧ v ∈ S.keys ++ tv [head] := among (C.windows.2 k)
theorem earlier' {fs} : v ∈ Spec.varsOf (S.earlier fs) ↔ Among v (.leaf ⟨.cell, 0, ""⟩ (S.earlier fs)) ∧ v ∈ S.keys ++ tv fs := among (z := .leaf _ _) (G.free fs)
end Closed
/-- The masks of K are the zone's. -/
def Fitting (K : Masks) (Z : Zone) (x : Both) : Prop := Fit' K Z x (G.keyed ++ onHeads)
variable [Zn Z] [Kit K]
theorem Fitting.fit (h : Fitting K Z x) (s : D ⊆ [cD, sideD, stateD, markD, edgeD, windowD] ++ (G.keyed ++ onHeads) := by part_of) : Fit' K Z x D :=
  have n {v : Var} (m : v.name ∈ [0, 1, 2, 3, 7, 10, 11, 12, 14, 29, 33, 67] := by simp) : K.find v = none := Kit.lacks.find m
  ((((((Fit'.free h n (KindZone.all [window])).free n (KindZone.all [edge])).free n (KindZone.all [mark])).free n (KindZone.all states)).free n
    (KindZone.all [side])).free n (KindZone.all headChannels)).mono s
theorem spareOf_cons {u : Axis} {A} (h : u.masks ≠ []) : spareOf (u :: A) k = spareOf A k := by
  have e n : firstSlot (u :: A) n = firstSlot A n + 1 := by simp [firstSlot, List.findIdx_cons, List.isEmpty_eq_false_iff.2 h]
  simp only [spareOf, e, List.find?_cons, List.drop_succ_cons, List.head!_cons, List.find?_nil]
  cases volume (A.drop (firstSlot A (roundUp k 4))) * k % 4 = 0 |> decide <;> cases volume (A.drop (firstSlot A k)) * k % 4 = 0 |> decide <;> rfl
theorem spare_group {A} : spareOf (Bd.group :: A) k = spareOf A k := spareOf_cons G.masked
theorem spare_heads {A} : spareOf (mixerHeads ++ A) k = spareOf (axis "member1" 2 :: A) k :=
  spare_group.trans (spareOf_cons (G.member.1 ▸ List.cons_ne_nil _ _))
abbrev groupsOf (E : Dict) : List Axes := Seats.groups S.B ++ ((S.g, gA) :: E).map (·.2)
variable {m : Menu.View} [Kinded Z m] {fields hashed A}
theorem berth (E : Dict) {vs ns} [y : Listed E vs ns] (A) [Z.Marks A] (j key) {T} (L : Lain p T fields sp hashed) (q : T.Perm (m.tokens ++ A))
    (u : (Readable.bare A).Perm (gA ++ E.axes) := by exact .rfl) (V : (atG E).Valid := by exact Dict.valid _) (o : key ∈ tableKeys := by decide +kernel)
    (fresh : 94 ∉ vs := by decide) : Berth K Z (atG E) p.grid ⟨cell j key, tok S.B (S.g :: E.vars)⟩ (groupsOf E) :=
  Berth.each ((S.g, gA) :: E) L.on.fair (L.sized ▸ q) V u Kit.plainly (Kit.plain j key o) (List.forall_mem_cons.2 ⟨by
    have : S.g.name ∈ [8, 210] := G.group.vars.subset (.head _)
    simp at this ⊢; omega, List.forall_mem_map.2 fun q i e => fresh (e ▸ y.vars.subset (List.mem_map_of_mem i))⟩)
theorem channels_eq : headChannels = [axis "channel0" 2, axis "channel1" 32] := by decide +kernel
theorem states_eq : states = [axis "state0" 2, axis "state1" 2, axis "state2" 32] := by decide +kernel
theorem bare_channels : Readable.bare (mixerHeads ++ headChannels) = gA ++ Dict.axes [(head, hA), cD] := by simp only [Dict.axes, List.flatMap, List.map, channels_eq]; rfl
theorem bare_states : Readable.bare (Bd.group :: side :: states) = gA ++ Dict.axes [sideD, stateD] := by simp only [Dict.axes, List.flatMap, List.map, states_eq]; rfl
abbrev AtHeads (K : Masks) (Z : Zone) (p : Part.V) (c : Spec.Cell) : Prop := Berth K Z onHeads p.grid c (groupsOf [(head, hA)])
/-- A new table at the cell c. -/
structure Fresh (K : Masks) (Z : Zone) (E : Dict) (c : Spec.Cell) (A : Axes) (fields : List (String × ℕ)) (hashed : Bool) (w sp : ℕ) (p : Part.V) (l : Log) : Prop where
  (lies : Lies p c.table (groupsOf E) w sp l) (lain : Lain p A fields sp hashed) (width : p.grid.table.width = w + sp ∧ 0 < w)
  berth : Berth K Z (atG E) p.grid c (groupsOf E)
variable (K Z)
theorem headWords (c j key w sp) {name} (hc : c = Super.entry S.B j key S.heads := by rfl) (e : widthOf fields = w ∧ spareOf [axis "member1" 2] w = sp ∧ 0 < w ∧ "spare" ∉ fields.map (·.1) := by decide +kernel)
    (o : key ∈ tableKeys := by decide +kernel) : Does (words.V m name mixerHeads fields hashed)
      (Fresh K Z [(head, hA)] c (wordAxes m mixerHeads) fields hashed w sp) := hc ▸
  (Super.Does.words Z _ _ sp ((spare_heads (A := [])).trans (e.1 ▸ e.2.1)) e.2.2.2).mono fun _ _ ⟨L, N⟩ =>
    ⟨e.1 ▸ L, N, ⟨e.1 ▸ N.width, e.2.2.1⟩, berth [(head, hA)] mixerHeads j _ N wordAxes_perm (o := o)⟩
theorem groupWords (c j key w sp) {name} (hc : c = Super.entry S.B j key [S.g] := by rfl) (e : widthOf fields = w ∧ spareOf [] w = sp ∧ 0 < w ∧ "spare" ∉ fields.map (·.1) := by decide +kernel)
    (o : key ∈ tableKeys := by decide +kernel) : Does (words.V m name [Bd.group] fields hashed)
      (Fresh K Z [] c (wordAxes m [Bd.group]) fields hashed w sp) := hc ▸
  (Super.Does.words Z _ _ sp (spare_group.trans (e.1 ▸ e.2.1)) e.2.2.2).mono fun _ _ ⟨L, N⟩ =>
    ⟨e.1 ▸ L, N, ⟨e.1 ▸ N.width, e.2.2.1⟩, berth [] [Bd.group] j _ N wordAxes_perm (o := o)⟩
theorem channelTable (j key w) {name} (e : widthOf fields = w ∧ spareOf [axis "member1" 2, axis "channel0" 2] w = 0 ∧ 0 < w ∧ "spare" ∉ fields.map (·.1))
    (o : key ∈ tableKeys := by decide +kernel) : Does (byToken.V m name (mixerHeads ++ headChannels) fields hashed)
      (Fresh K Z [(head, hA), cD] (Super.entry S.B j key S.channels) (m.tokens ++ (mixerHeads ++ headChannels)) fields hashed w 0) :=
  (Super.Does.byToken Z (A := mixerHeads ++ headChannels) _ _ 0 ⟨List.cons_ne_nil _ _, by rw [channels_eq]; rfl⟩
    (by rw [channels_eq]; exact (spare_heads (A := [axis "channel0" 2])).trans (e.1 ▸ e.2.1)) e.2.2.2).mono fun _ _ ⟨L, N⟩ =>
    ⟨e.1 ▸ L, N, ⟨e.1 ▸ N.width, e.2.2.1⟩, berth [(head, hA), cD] (mixerHeads ++ headChannels) j _ N .rfl (.of_eq bare_channels) (o := o)⟩
end Readable.Direct.Mamba
