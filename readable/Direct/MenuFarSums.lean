-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums over kinds that have switches of their own. -/
import Direct.MenuHeads
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
variable [Setting] {Z Y : Zone} {x : Both} {D : Dict} {a b : Tensor.V} {f g γ : Env → ℤ} {t : Grid.V} {A : Axes} {u : Atom.V} {k : ℕ}
/-- It has a product of several factors, and so is no form. -/
def Formless (a : Tensor.V) : Prop := ∃ s ∈ a.terms, 2 ≤ s.factors.length
theorem Formless.no (h : Formless a) : Tensor.form?.V a = none ∧ Tensor.number?.V a = none := by
  obtain ⟨s, m, k⟩ := h
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun ⟨_, _⟩ e => ?_, Option.eq_none_iff_forall_ne_some.2 fun _ e => ?_⟩
  · obtain ⟨_, -, rfl⟩ := form?_some e; cases List.mem_singleton.1 m; simp at k
  · obtain rfl | ⟨rfl, -⟩ := number?_some e; exacts [by cases List.mem_singleton.1 m; simp at k, nomatch m]
theorem Formless.add (h : Formless b) : Formless (a + b) ∧ Formless (b + a) := by
  have n := h.no; obtain ⟨s, m, k⟩ := h
  constructor <;> simp only [HAdd.hAdd, Add.add, Tensor.add.V, n] <;> rcases Tensor.form?.V a with _ | ⟨_, _⟩ <;> cases Tensor.number?.V a <;> exact ⟨s, by simp [m], k⟩
/-- Of two single terms with factors. -/
theorem Formless.mul (p : Tensor.form?.V a = none ∨ Tensor.number?.V b = none) (q : Tensor.form?.V b = none ∨ Tensor.number?.V a = none)
    (h : ∃ s ∈ a.terms, s.factors ≠ []) (one : a.terms.length = 1) (one' : b.terms.length = 1) (h' : ∃ s ∈ b.terms, s.factors ≠ []) : Formless (a * b) := by
  obtain ⟨_, _, _, ⟨x, y⟩ | ⟨x, y⟩, -⟩ | e := mul_cases a b; · simp [x, y] at p
  · simp [x, y] at q
  obtain ⟨s, m, k⟩ := h; obtain ⟨s', m', k'⟩ := h'
  rw [e, united, united, if_neg (by omega), if_neg (by omega)]
  refine ⟨_, List.mem_flatMap.2 ⟨s, m, List.mem_map_of_mem m'⟩, ?_⟩
  have := List.length_pos_of_ne_nil k; have := List.length_pos_of_ne_nil k'
  simp only [TermOf.times.V, TermOf.renamed.V, List.length_append, List.length_map]; omega
theorem Formless.times (h : Formless b) (ne : a.terms ≠ []) (r : Tensor.reads.V a = []) : Formless (a * b) ∧ Formless (b * a) := by
  have n := h.no; obtain ⟨s, m, k⟩ := h; obtain ⟨s', m'⟩ := List.exists_mem_of_ne_nil _ ne
  constructor
  · obtain ⟨_, _, _, ⟨x, y⟩ | ⟨x, y⟩, -⟩ | e := mul_cases a b; iterate 2 simp_all
    rw [e, united, united, if_neg (by simp [r]), if_neg (by simp [r])]
    exact ⟨_, List.mem_flatMap.2 ⟨s', m', List.mem_map_of_mem m⟩, by simp only [TermOf.times.V, TermOf.renamed.V, List.length_append, List.length_map]; omega⟩
  · obtain ⟨_, _, _, ⟨x, y⟩ | ⟨x, y⟩, -⟩ | e := mul_cases b a; iterate 2 simp_all
    rw [e, united, united, if_neg (by simp [r]), if_neg (by simp [r])]
    exact ⟨_, List.mem_flatMap.2 ⟨s, m, List.mem_map_of_mem m'⟩, by simp only [TermOf.times.V, List.length_append]; omega⟩
theorem Formless.summed (h : FormOn t a) (ne : u.axes ≠ [] ∧ (Tensor.summed.V a A).axes ≠ []) : Formless (↑u * Tensor.summed.V a A) := .mul (.inr (Eqs.no_number ne.2)) (.inr (Eqs.no_number ne.1)) ⟨_, .head _, nofun⟩ rfl (single_summed h.single) <| by
  obtain ⟨_, h⟩ := h; obtain ⟨_, -, rfl⟩ := form?_some h; exact ⟨_, .head _, nofun⟩
theorem Formless.added {l} (h : Formless b) : Tensor.form?.V (added.V (l ++ [b])) = none := by unfold Readable.added.V; rw [List.foldl_append]; exact h.add.1.no.1
theorem Eqs.sub_one (h : Eqs Z x D a f) (n : Tensor.form?.V a = none) : Eqs Z x D (a - 1) fun e => f e - 1 := .of (h.val.add' (Has.ofNat (n := 1)).val.neg (.inr rfl) (.inr n)) fun η e m i => by simp [h.2 η e m i, sub_eq_add_neg]
theorem public_number {c} : Tensor.reads.V (Tensor.number.V c) = [] := by unfold Tensor.number.V; split <;> rfl
theorem public_add (h : Tensor.reads.V a = []) (h' : Tensor.reads.V b = []) (G : (Tensor.form?.V a = none ∨ Tensor.form?.V b = none ∧ Tensor.number?.V b = none) ∧
    (Tensor.form?.V b = none ∨ Tensor.form?.V a = none ∧ Tensor.number?.V a = none)) : Tensor.reads.V (a + b) = [] := by
  have k {A} {a b : Tensor.V} (h : Tensor.reads.V a = []) (h' : Tensor.reads.V b = []) : Tensor.reads.V ⟨A, a.terms ++ b.terms⟩ = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, mem_reads, List.mem_append] at h h' ⊢
    exact fun i ⟨s, m, k⟩ => m.elim (h i ⟨s, ·, k⟩) (h' i ⟨s, ·, k⟩)
  obtain ⟨c, d, -, -, e⟩ | ⟨_, _, _, ⟨x, y⟩ | ⟨x, y⟩, -⟩ | ⟨_, -, e⟩ | ⟨_, _, _, _, x, y, -⟩ | e := add_cases a b
  exacts [e ▸ public_number, by simp [x, y] at G, by simp [x, y] at G, e ▸ k h' h, by simp [x, y] at G, e ▸ k h h']
theorem public_mul (h : Tensor.reads.V a = []) (h' : Tensor.reads.V b = []) (G : (Tensor.form?.V a = none ∨ Tensor.number?.V b = none) ∧
    (Tensor.form?.V b = none ∨ Tensor.number?.V a = none)) : Tensor.reads.V (a * b) = [] := by
  obtain ⟨_, _, _, ⟨x, y⟩ | ⟨x, y⟩, -⟩ | e := mul_cases a b; · simp [x, y] at G
  · simp [x, y] at G
  refine List.eq_nil_iff_forall_not_mem.2 fun j k => ?_
  rw [e, mem_reads] at k
  simp only [united, h, h', ne_eq, not_true, and_false, if_false, List.mem_flatMap, List.mem_map] at k
  obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, w, k, r⟩ := k
  rcases List.mem_append.1 k with k | k; · exact List.not_mem_nil (h ▸ mem_reads.2 ⟨s, hs, w, k, r⟩)
  obtain ⟨v, l, rfl⟩ := List.mem_map.1 k; exact List.not_mem_nil (h' ▸ mem_reads.2 ⟨t, ht, v, l, r⟩)
theorem public_summed (h : Tensor.reads.V a = []) : Tensor.reads.V (Tensor.summed.V a A) = [] := List.eq_nil_iff_forall_not_mem.2 fun i k => by
  obtain ⟨_, m, _, o, l⟩ := mem_reads.1 k; obtain ⟨s, m', rfl⟩ := List.mem_map.1 m; obtain ⟨f, j, rfl⟩ := List.mem_map.1 o
  refine (List.mem_append.1 j).elim (fun j => List.not_mem_nil (h ▸ mem_reads.2 ⟨s, m', f, j, l⟩)) fun j => ?_
  obtain ⟨q, -, b⟩ := List.mem_filterMap.1 j; split at b <;> cases b; cases l
theorem public_pow {n} : Tensor.reads.V ((OfNat.ofNat n : Tensor.V) ^ k) = [] := by
  obtain ⟨_, e⟩ := (Numeral.ofNat (k := n)).pow (k := k); obtain e | ⟨e, -⟩ := number?_some e <;> rw [e] <;> rfl
theorem public_atom (h : u.reads = []) : Tensor.reads.V u = [] := by simp [Tensor.reads.V, h]
variable [M : Outline] {B : Batch} [Classy B] {m : Menu.View} [Kinded Y m] {late beyond : Atom.V}
/-- The factor of rows that see a single segment. -/
abbrev coarserBy (m : Menu.View) (late beyond : Tensor.V) : Tensor.V := 32 - 31 * (View.on.V m * late + (1 - View.on.V m) * beyond)
include Y B
omit Y B in
theorem coarse_parts (r : late.reads = [] ∧ beyond.reads = []) : let s := View.on.V m * late + (1 - View.on.V m) * beyond
    Tensor.reads.V (1 - View.on.V m) = [] ∧ Tensor.reads.V s = [] ∧ Formless s ∧ Formless (31 * s) ∧ Formless (-(31 * s)) ∧ Tensor.number?.V ((1 - View.on.V m) * beyond) = none := by
  have a : Formless (View.on.V m * late) := .mul (.inl rfl) (.inr rfl) ⟨_, .head _, nofun⟩ rfl rfl ⟨_, .head _, nofun⟩
  have b : Formless ((1 - View.on.V m) * beyond) := by
    obtain ⟨_, _, _, ⟨x, -⟩ | ⟨-, x⟩, -⟩ | e := mul_cases (1 - View.on.V m) beyond; iterate 2 cases x
    exact e ▸ ⟨_, .head _, le_rfl⟩
  have c := (a.add (a := (1 - View.on.V m) * beyond)).2; have d := (c.times (a := 31) nofun rfl).1
  exact ⟨rfl, public_add (public_mul rfl (public_atom r.1) ⟨.inl rfl, .inr rfl⟩) (public_mul rfl (public_atom r.2) ⟨.inl rfl, .inr rfl⟩) ⟨.inl a.no.1, .inl b.no.1⟩,
    c, d, (d.times (a := Tensor.number.V (-1)) (by simp [Tensor.number.V]) rfl).2, b.no.2⟩
theorem coarse_by (r : late.reads = [] ∧ beyond.reads = []) (G : (late : Tensor.V).Good ∧ (beyond : Tensor.V).Good) : Coarse (coarserBy m late beyond) := by
  obtain ⟨-, o, n, p, q, -⟩ := coarse_parts (m := m) r; replace q := q.no
  obtain ⟨y, e, h⟩ := showsOn_on (Z := Y) (m := m); have F : (View.on.V m).Fair := e ▸ .shows h
  have F' := ((F.mul G.1.1).add ((Tensor.V.Fair.ofNat (k := 1)).sub F |>.mul G.2.1))
  refine ⟨public_add rfl (public_mul (public_mul rfl o ⟨.inl rfl, .inl n.no.1⟩) rfl ⟨.inl p.no.1, .inl rfl⟩) ⟨.inl rfl, .inl q.1⟩, ?_, fun v μ k => ?_⟩
  · simp only [coarserBy, HSub.hSub, Sub.sub, HAdd.hAdd, Add.add] at q ⊢
    rw [Tensor.add.V, q.1, q.2]; exact ⟨⟨32, []⟩, List.mem_append_right _ (.head _), rfl⟩
  have on v μ (k : (View.on.V m).Bears v μ) : v = slot := by
    obtain ⟨w, i, j, -⟩ := h.1.1.bears.1 (e ▸ k); cases List.mem_singleton.1 i; exact j.symm.trans (Inner.bare (Z := Y))
  have no {c} : ¬(OfNat.ofNat c : Tensor.V).Bears v μ := bears_number number?_number
  replace k := (bears_mul .ofNat F' (((bears_sub .ofNat (Tensor.V.Fair.ofNat.mul F')).1 k).resolve_left no)).resolve_left no
  rcases (bears_add (F.mul G.1.1) ((Tensor.V.Fair.ofNat.sub F).mul G.2.1)).1 k with k | k
  · exact on _ _ ((bears_mul F G.1.1 k).resolve_right (G.1.plain _ _))
  · exact on _ _ (((bears_sub .ofNat F).1 ((bears_mul (Tensor.V.Fair.ofNat.sub F) G.2.1 k).resolve_right (G.2.plain _ _))).resolve_left no)
theorem Eqs.coarserBy (r : late.reads = [] ∧ beyond.reads = []) (h : Is x D late f) (h' : Is x D beyond g) (s : ∀ e, Ok e → γ e = if Y.up then 1 else 0) :
    Eqs Z x D (coarserBy m late beyond) fun e => 32 - 31 * (γ e * f e + (1 - γ e) * g e) := by
  obtain ⟨p, o, n, -, q, w⟩ := coarse_parts (m := m) r
  have on : Eqs Z x D (View.on.V m) γ := Eqs.on (Z := Y) s
  have one {k} : Eqs Z x D (OfNat.ofNat k) fun _ => k := Zoned.ofNat.1
  have add {a b f g} (h : Eqs Z x D a f) (h' : Eqs Z x D b g) (p q) : Eqs Z x D (a + b) fun e => f e + g e :=
    .of (h.val.add' h'.val p q) fun η e m i => by simp [h.2 η e m i, h'.2 η e m i]
  have rest := (add one on.neg (.inr rfl) (.inl rfl)).mul h'.on.1 (.inl p)
  have a : Formless (View.on.V m * late) := .mul (.inl rfl) (.inr rfl) ⟨_, .head _, nofun⟩ rfl rfl ⟨_, .head _, nofun⟩
  exact (add one (one.mul (add (on.mul h.on.1 (.inl rfl)) rest (.inl a.no.2) (.inl w)) (.inl rfl)).neg (.inr q.no.1) (.inr rfl)).congr fun _ _ _ _ => by push_cast; ring
end Readable.Direct
