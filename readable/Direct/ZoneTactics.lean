-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tactics for side conditions in zones: fair, form_on, one_term, dark, wears. -/
import Direct.Zone
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec
variable [Setting] {Z : Zone} {x : Both} {D : Dict} {a b : Tensor.V} {f g : Env → ℤ} {t : Grid.V} {c : Spec.Cell} {A B C : Axes} {v : Var} {y : Atom.V}
  {n : Nm} {groups : List Axes} {k : ℕ} {P : Place → Prop} {p : Prop}
theorem Eqs.fair (h : Eqs Z x D a f) : a.Fair := h.1
theorem Off.fair (h : Off x a P) : a.Fair := h.1
theorem Wears.fair (h : Wears a A) : a.Fair := h.1
theorem NamedOn.fair (h : NamedOn x n groups A y) : (y : Tensor.V).Fair := h.off.1
theorem Is.fair (h : Is x D a f) : a.Fair := h.1.1
theorem Named.fair (h : Named x n groups a) : a.Fair := h.1.1
theorem SitsOn.fair (h : SitsOn Z x D t c) : t.Fair := h.1.1
theorem Sits.fair (h : Sits x D t c) : t.Fair := h.1.fair
theorem FormOn.field {key} : FormOn t (Grid.field.V t key) := ⟨_, form?_form⟩
theorem FormOn.add_number (h' : Numeral b) (h : FormOn t a) : FormOn t (a + b) := (h.shift h').1
theorem FormOn.number_add (h' : Numeral b) (h : FormOn t a) : FormOn t (b + a) := (h.shift h').2.1
theorem FormOn.sub_number (h' : Numeral b) (h : FormOn t a) : FormOn t (a - b) := (h.shift h').2.2.1
theorem FormOn.number_sub (h' : Numeral b) (h : FormOn t a) : FormOn t (b - a) := (h.shift h').2.2.2.1
theorem FormOn.mul_number (h' : Numeral b) (h : FormOn t a) : FormOn t (a * b) := (h.shift h').2.2.2.2.1
theorem FormOn.number_mul (h' : Numeral b) (h : FormOn t a) : FormOn t (b * a) := (h.shift h').2.2.2.2.2
theorem FormOn.single (h : FormOn t a) : a.terms.length = 1 := h.axes.2
theorem Wears.add_left (h : Wears a A) (G : b.Fair) : Wears (a + b) A := (h.left G).1
theorem Wears.sub_left (h : Wears a A) (G : b.Fair) : Wears (a - b) A := (h.left G).2
theorem Wears.add_right (h : Wears b A) (G : a.Fair) : Wears (a + b) A := (h.right G).1
theorem Wears.sub_right (h : Wears b A) (G : a.Fair) : Wears (a - b) A := (h.right G).2
theorem Wears.mul_left (h : Wears a A) (G : b.Fair) (one : a.terms.length = 1 ∨ Tensor.reads.V a = [] ∨ Tensor.reads.V b = []) (ne : b.terms ≠ []) :
    Wears (a * b) A := (h.mul G one ne).1
theorem Wears.mul_right (h : Wears a A) (G : b.Fair) (one : a.terms.length = 1 ∨ Tensor.reads.V a = [] ∨ Tensor.reads.V b = []) (ne : b.terms ≠ []) :
    Wears (b * a) A := (h.mul G one ne).2
theorem Dark.sub (h : Dark Z x a A) (s : B ⊆ A) : Dark Z x a B := h.mono fun _ _ q => ⟨q.1, fun l => q.2 fun v m => l v (s m)⟩
theorem Dark.of (h : Off x a (¬Alive (many C) ·)) (e : C = A) (m : Z.Marks A) (s : ∀ u ∈ B, u ∈ Readable.bare A ∨ ∀ i, Z.live u i) : Dark Z x a B := (e ▸ h).dark s
theorem Dark.of' (h : Off x a (¬Alive C ·)) (e : C = A) (m : Z.Marks A) (s : ∀ u ∈ B, u ∈ Readable.bare A ∨ ∀ i, Z.live u i) : Dark Z x a B := (e ▸ h).dark' s
theorem Off.shutOf (h : Off x a (¬Alive (many C) ·)) (e : C = A) (m : Z.Marks A) (w : Z.Switched A) : Off x a fun _ => ¬Z.up := (e ▸ h).shut w
theorem Off.shutOf' (h : Off x a (¬Alive C ·)) (e : C = A) (w : Z.Switched A) : Off x a fun _ => ¬Z.up := (e ▸ h).shut' w
theorem Off.formOn (h : FormOn t a) (G : a.Fair) : Off x a (¬Alive (Grid.sized.V t) ·) := h.off G
theorem Off.summed' (h : Off x a fun _ => p) (q : Proper (Readable.bare A)) : Off x (Tensor.summed.V a A) fun _ => p := h.summed q fun _ _ _ => id
theorem Dark.summed (h : Dark Z x a B) (q : Proper (Readable.bare A)) (s : ∀ u ∈ B, u ∉ Readable.bare A) : Dark Z x (Tensor.summed.V a A) B :=
  Off.summed h q fun _ _ e o => ⟨o.1, fun l => o.2 fun u m => e u (s u m) ▸ l u m⟩
theorem Wears.of (h : Wears a C) (e : C = A) (s : B ⊆ A) : Wears a B := (e ▸ h).sub s
theorem single_mul (h : a.terms.length = 1) (h' : b.terms.length = 1) : (a * b).terms.length = 1 := by
  obtain ⟨_, _, _, -, e⟩ | e := mul_cases a b <;> rw [e]; · rfl
  obtain ⟨_, p⟩ := List.length_eq_one_iff.1 h; obtain ⟨_, q⟩ := List.length_eq_one_iff.1 h'
  simp [united, p, q]
theorem single_neg (h : a.terms.length = 1) : (-a).terms.length = 1 := single_mul h rfl
theorem single_scaled (h : a.terms.length = 1) : (Tensor.scaled.V (2 ^ k) a).terms.length = 1 := by simpa [Tensor.scaled.V]
theorem single_summed (h : a.terms.length = 1) : (Tensor.summed.V a A).terms.length = 1 := by simpa [Tensor.summed.V]
theorem single_rename (h : a.terms.length = 1) : (Tensor.rename.V a A B).terms.length = 1 := by simpa [Tensor.rename.V]
theorem single_atom : (y : Tensor.V).terms.length = 1 := rfl
theorem single_intCast {z : ℤ} (h : z ≠ 0) : (z : Tensor.V).terms.length = 1 := by
  show (Tensor.number.V z).terms.length = 1; simp [Tensor.number.V, h]
theorem single_natCast (h : k ≠ 0) : (k : Tensor.V).terms.length = 1 := single_intCast (z := k) (by simpa)
theorem single_ofNat (h : k ≠ 0) : (OfNat.ofNat k : Tensor.V).terms.length = 1 := single_natCast h
theorem some_terms (h : a.terms.length = 1) : a.terms ≠ [] := fun e => by simp [e] at h
/-- Finds that a table is in order. -/
syntax "fair_grid" : tactic
macro_rules | `(tactic| fair_grid) => `(tactic| with_reducible first
  | assumption | (apply SitsOn.fair; assumption) | (apply FieldsOn.fair; assumption) | (apply Grid.V.Good.fair; good_grid) | (apply Sits.fair; assumption))
/-- Side conditions on lists of axes. More rules may be added. -/
syntax "on_axes" : tactic
macro_rules | `(tactic| on_axes) => `(tactic| first
  | with_reducible first | assumption | exact fun _ => Or.inl | exact List.Subset.refl _ | (apply Dict.Valid.proper; assumption)
  | (simp +contextual [bare_append]; done) | (simp +contextual [Readable.bare]; done) | (simp +contextual [*]; done))
/-- One step of fair. More rules may be added. -/
syntax "fair_step" : tactic
macro_rules | `(tactic| fair_step) => `(tactic| with_reducible first
  | assumption | (apply Zoned.fair; assumption) | (apply Eqs.fair; assumption) | (apply NamedOn.fair; assumption)
  | apply Tensor.V.Fair.add | apply Tensor.V.Fair.sub | apply Tensor.V.Fair.mul | apply Tensor.V.Fair.neg | apply Tensor.V.Fair.pow
  | apply Tensor.V.Fair.scaled | apply Tensor.V.Fair.div | apply Tensor.V.Fair.named
  | exact Tensor.V.Fair.ofNat | exact Tensor.V.Fair.natCast | exact Tensor.V.Fair.intCast | (apply Tensor.V.Fair.run; fair_grid) | (apply Tensor.V.Fair.field; fair_grid) | (apply Tensor.V.Fair.number; fair_grid)
  | (apply Off.fair; assumption) | (apply Wears.fair; assumption) | (apply Is.fair; assumption) | (apply Named.fair; assumption)
  | (apply Tensor.V.Good.toFair; assumption) | (apply Tensor.V.Fair.shows; assumption) | (apply Tensor.V.Fair.shows'; assumption) | (apply Tensor.V.Fair.stores; assumption)
  | (apply Tensor.V.Fair.summed; swap; on_axes) | (apply Tensor.V.Fair.fix; rotate_left; (· on_axes); on_axes)
  | (apply Tensor.V.Fair.rename; rotate_left; (· on_axes); (· on_axes); on_axes) | (apply Tensor.V.Fair.confined; swap; on_axes))
/-- The tensor is in order, by facts on its parts in the context. -/
macro "fair" : tactic => `(tactic| repeat' fair_step)
macro "numeral" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact Numeral.ofNat | exact Numeral.natCast | exact Numeral.intCast
  | apply Numeral.add | apply Numeral.sub | apply Numeral.mul | apply Numeral.neg | apply Numeral.pow)
/-- The tensor is a form of the table. -/
macro "form_on" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact FormOn.run | exact FormOn.field | apply FormOn.neg
  | (apply FormOn.add_number; (· numeral)) | (apply FormOn.number_add; (· numeral)) | (apply FormOn.sub_number; (· numeral))
  | (apply FormOn.number_sub; (· numeral)) | (apply FormOn.mul_number; (· numeral)) | (apply FormOn.number_mul; (· numeral))
  | apply FormOn.add | apply FormOn.sub)
/-- The tensor is a single term. -/
macro "one_term" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact single_atom | (apply FormOn.single; form_on; done) | apply single_mul | apply single_neg | apply single_scaled
  | apply single_summed | apply single_rename | (apply single_ofNat; omega) | (apply single_natCast; positivity) | (apply single_intCast; positivity))
/-- The masks that make an atom or a form 0. -/
macro "dead_at" : tactic => `(tactic| with_reducible first
  | (apply NamedOn.off; assumption) | (apply Off.stores; assumption; fair; done) | (apply Off.shows; assumption)
  | (apply Off.formOn; (· form_on); fair; done) | assumption)
macro "sized_eq" : tactic => `(tactic| with_reducible first | assumption | rfl)
/-- The tensor is 0 there (Off, Dark), by facts on its parts in the context: all terms of a sum are, or one factor of a product is.
Masks of atoms and tables count through Zone.Marks, Zone.Switched and an equation for the table's sized axes. -/
syntax "dark" : tactic
macro_rules | `(tactic| dark) => `(tactic| with_reducible first
  | assumption | dead_at
  | (apply Dark.of; (· dead_at); (· sized_eq); (· with_reducible_and_instances infer_instance); on_axes)
  | (apply Dark.of'; (· dead_at); (· sized_eq); (· with_reducible_and_instances infer_instance); on_axes)
  | (apply Off.shutOf; (· dead_at); (· sized_eq); (· with_reducible_and_instances infer_instance); assumption)
  | (apply Off.shutOf'; (· dead_at); (· sized_eq); assumption)
  | apply Off.add <;> dark | apply Off.sub <;> dark | (apply Off.neg; dark) | (apply Off.scaled; dark)
  | (apply Off.left; (· dark); fair; done) | (apply Off.right; swap; (· dark); fair; done)
  | (apply Off.summed'; (· dark); on_axes) | (apply Dark.summed; (· dark); (· on_axes); on_axes)
  | (apply Dark.sub; assumption; on_axes) | (apply Off.stores'; assumption; dark)
  | (apply Dark.free; swap; (· on_axes); fair; done))
/-- The tensor has the masks of these axes: one term of a sum has them, or a single term that is a factor. -/
syntax "wears" : tactic
macro "wears_mul" : tactic => `(tactic| ((· wears); (· fair); (· first | assumption | (left; one_term; done) | (simp [*]; done)); first | assumption | (apply some_terms; one_term; done)))
macro_rules | `(tactic| wears) => `(tactic| with_reducible first
  | assumption
  | (apply Wears.of
     · first
       | (apply Wears.named; assumption) | (apply Wears.stores; assumption; fair; done) | (apply Wears.shows; assumption)
       | (apply Wears.atom; assumption; fair; done) | (apply FormOn.wears; (· form_on); fair; done) | assumption
     · sized_eq
     on_axes)
  | (apply Wears.add_left; (· wears); fair; done) | (apply Wears.add_right; (· wears); fair; done)
  | (apply Wears.sub_left; (· wears); fair; done) | (apply Wears.sub_right; (· wears); fair; done)
  | (apply Wears.neg; wears) | (apply Wears.scaled; wears)
  | (apply Wears.mul_left; wears_mul) | (apply Wears.mul_right; wears_mul)
  | (apply Wears.summed; (· wears); (· on_axes); on_axes)
  | (apply Wears.nil; swap; (· on_axes); fair; done)
  | apply Wears.append <;> wears)
end Readable.Direct
