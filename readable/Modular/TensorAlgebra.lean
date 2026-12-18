-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The values of public tensors, of stored ones, and of parts. -/
import Modular.TensorForms
noncomputable section
namespace Readable.Direct.Mod
open Finset TermOf
local notation "𝔽" => Mod.F
variable [Setting] {θ : Tabs 𝔽} {η : Place} {a : Tensor.V} {A B : Axes} {n : ℕ} {x : Atom.V} {f : Place → 𝔽}
theorem makes_given_dense {shape l} : Makes (V.given shape (.dense l)) fun y =>
    y.shape = shape ∧ ∀ is, KL.In is (tops shape) → y is = signed (l.getD (KL.flat (tops shape) is) 0) :=
  Makes.given.mono fun y h => h ▸ ⟨rfl, fun is k => by simp only [LeafV.of, listed, datumOf, KL.Bridge.Datum.val, k, if_true, least_signed]⟩
theorem makes_given_pick {m l} : Makes (V.given [n, m] (.pick l)) fun y => ∀ i < n, ∀ j < m, y [i, j] = if j = l.getD i 0 then 1 else 0 :=
  Makes.given.mono fun y h i a j b => by
    simp [h, LeafV.of, listed, datumOf, KL.Bridge.Datum.val, KL.In, tops, KL.flat, KL.volume, Nat.le_sub_one_of_lt, a, b, apply_ite ZMod.valMinAbs]
/-- A map, which reads the indices on both runs of axes. -/
theorem oneHot_index (p : Proper (A ++ B)) {e : Values} {v : ℕ → ℕ} (h : ∀ η, InRange η → e ((A ++ B).map η) = if index B η = v (index A η) then 1 else 0) :
    OneHot A.length (sizes (A ++ B)) e := fun is js a b k => by
  obtain ⟨η, r, rfl⟩ := exists_place p.1 a; obtain ⟨ξ, s, rfl⟩ := exists_place p.1 b
  have k : ∀ w ∈ A, η w = ξ w := by simpa using k
  have q := (p.of_sub (List.nodup_append.1 p.1).2.1 (List.subset_append_right ..)).volume_pos
  rw [h η r, h ξ s, ← index_congr k]
  refine ⟨by split <;> simp, fun z => ?_⟩
  split_ifs with y u; exacts [absurd (List.map_congr_left (List.forall_mem_append.2 ⟨k, index_inj r s q (y.trans u.symm)⟩)) z, by simp, by simp, by simp]
theorem Has.fix (h : Has a θ f) (p : Proper A) : Has (Tensor.fix.V a A n) θ (sumOn A fun η => if index A η = n then f η else 0) := by
  simp only [Tensor.fix.V, Atom.laid.V, p.2.1.unmasked.bare]
  refine (Has.summed (Has.mul (f := fun η => if index A η = n then 1 else 0) (Has.atom p rfl
    (fun u => ⟨p.1, u, List.forall_mem_map.2 fun v m => (u v m).2, rfl, rfl, rfl, rfl, fun h => absurd rfl h,
      fun θ θ' _ => funext fun _ => by simp only [atom_val_eq, Kind.V.val], oneHot_index (A := []) (v := fun _ => n) p fun η _ => by simp [flat_map'],
      fun h => absurd rfl h, fun _ => by simp⟩) (by simp) fun η _ => ?_) h) p.1 p.2.1).congr (by simp)
  simp [Kind.V.val, flat_map']
theorem mem_fix (p : Bare A) {v} : v ∈ (Tensor.fix.V a A n).axes ↔ v ∈ a.axes ∧ v ∉ A := by
  simp +contextual [Tensor.fix.V, mem_summed p, mem_mul, Atom.laid.V, p.unmasked.bare]
theorem axes_named (p : Bare A) {name stored} : (Tensor.named.V a name A stored).axes = A := p.unmasked.bare

theorem has_weight {c part rows line} (p : Proper x.axes) (k : x.kind = .weight c part rows line) (r : c ∈ x.reads) (t : x.tag.number = none)
    (h : x.parts = [] ∧ (∀ m ∈ x.masks, m = []) ∧ x.way = 0 ∧ x.beside = [] ∧ x.onLimb = none ∧ x.reach = 92) :
    Has x θ fun η => θ c [part, index x.axes η] :=
  let ⟨a, b, c, d, e, f⟩ := h
  Has.atom p rfl (fun u => ⟨p.1, u, b, c, d, e, f, fun z => absurd a z, fun θ θ' z => funext fun _ => by simp only [atom_val_eq, k, Kind.V.val, z _ r],
    by simp only [k], fun z => absurd t z, fun _ => by simp only [k]⟩) (by simp [a]) fun η _ => by simp only [k, Kind.V.val, flat_map']
theorem gives_tagged : Gives (Atom.tagged.V x) n fun y n' => ∃ id, n ≤ id ∧ id < n' ∧ y = { x with tag := ⟨some id, x.core⟩ } :=
  .bind (.bind .fresh fun id _ _ h => .pure (Q := fun y n' => ∃ id, n ≤ id ∧ id < n' ∧ y = TagV.mk (some id) x.core) ⟨id, h.1, h.2, rfl⟩)
    fun _ _ _ ⟨id, a, b, e⟩ => .pure ⟨id, a, b, e ▸ rfl⟩
theorem gives_numbered : Gives (Atom.numbered.V x) n fun y n' => ∃ id, (n ≤ id ∧ id < n') ∧
    (x.axes.Nodup ∧ (∀ v ∈ x.axes, 0 < v.size) ∧ ∀ i ∈ x.reads, i < id) ∧ y = { x with id, tag := ⟨some id, x.core⟩ } :=
  .bind gives_tagged fun _ _ _ ⟨id, a, b, e⟩ => .bind .require fun _ _ le h => .pure ⟨id, ⟨a, b.trans_le le⟩, by simpa [e] using h, e ▸ rfl⟩
theorem gives_stored {name} (b : Bare A) : Gives (stored.V name a A) n fun x n' =>
    (x.axes = A ∧ Proper A) ∧ (∀ i ∈ x.reads, i < n') ∧ ∀ θ f, Has a θ f → Has x θ f :=
  .bind .require fun _ _ _ h => gives_numbered.mono fun y _ _ ⟨id, lt, k, e⟩ => by
    rw [axes_named b] at k; have p : Proper A := ⟨k.1, b, k.2.1⟩
    simp only [b.unmasked.bare, within, decide_eq_true_eq, List.all_eq_true, List.mem_filter, and_imp] at h
    exact e ▸ ⟨⟨axes_named b, p⟩, fun i m => (k.2.2 i m).trans lt.2, fun θ f g => has_named g p h.1 (fun _ => rfl) nofun⟩
/-- A public tensor on these axes. -/
def Shows (x : Atom.V) (A : Axes) (f : Place → 𝔽) : Prop := x.axes = A ∧ ∀ θ, Has x θ f
theorem Shows.proper (h : Shows x A f) : Proper A := h.1 ▸ (h.2 0).1.axes
theorem Shows.of {g} (h : Shows x A f) (e : Proper A → ∀ η, InRange η → f η = g η) : Shows x A g := ⟨h.1, fun θ => (h.2 θ).congr (e h.proper)⟩
theorem Shows.bulk (h : Shows x A f) : Shows { x with bulk := n } A f := by
  have e θ : Atom.V.val θ { x with bulk := n } = x.val θ := funext fun _ => atom_val_eq.trans (atom_val_eq (a := x)).symm
  obtain ⟨G, c⟩ := good_atom.1 (h.2 0).1; obtain ⟨F, G⟩ := Atom.V.good_iff.1 G
  exact ⟨h.1, fun θ => ⟨good_atom.2 ⟨Atom.V.good_iff.2 ⟨{ F with
    parts := by simpa only [e] using F.parts, reads := by simpa only [e] using F.reads
    tagged := fun z => (F.tagged z).trans (by funext c; simp only [Atom.V.core, e]) }, G⟩, c⟩,
    fun η r => by rw [val_atom, e, ← (h.2 θ).2 η r, val_atom]⟩⟩
theorem makes_knownOn (b : Bare A) {entry name} (small : ∀ is, List.Forall₂ (· < ·) is (sizes A) → Modest 127 (entry is) := by intros; trivial) : Makes (knownOn.V A entry name) (Shows · A fun η => entry (A.map η)) :=
  (makes_known b.unmasked small).mono fun y ⟨G, e, k, _⟩ =>
    ⟨e, fun θ => ⟨good_atom.2 ⟨G, fun v m => (b v (e ▸ m)).1⟩, fun η _ => by rw [val_atom, atom_val_eq, k, e]; rfl⟩⟩
theorem makes_vectorOn (b : Bare A) {entry} (small : ∀ i, Modest 127 (entry i) := by intros; trivial) : Makes (vectorOn.V A entry) (Shows · A fun η => entry (index A η)) :=
  (makes_knownOn b fun _ _ => small _).mono fun _ h => h.of fun _ _ _ => congrArg entry flat_map'
theorem makes_numbers' (b : Bare A) {values : List ℤ} :
    Makes (numbers.V A values) fun y => Shows y A (fun η => signed (values.getD (index A η) 0)) ∧ values.length = volume A := by
  refine .bind .require fun _ l => ?_
  have l : values.length = volume A := by simpa using l
  have many : Makes (dense.V (sizes A) values) fun y => (∀ is, List.Forall₂ (· < ·) is (sizes A) → Modest 127 (y is)) ∧
      (Proper A → ∀ η, InRange η → y (A.map η) = signed (values.getD (index A η) 0)) :=
    makes_given_dense.mono fun y h => ⟨fun is k => h.2 is (List.forall₂_map_right_iff.2 (k.imp fun _ _ => Nat.le_sub_one_of_lt)) ▸ .int (signed_le _),
      fun p η r => by rw [h.2 _ (in_sizes p.2.2 r).1, (in_sizes p.2.2 r).2.1]; simp [l, index_lt r p.volume_pos]⟩
  obtain _ | ⟨z, _ | _⟩ := values
  · exact many.bind fun _ h => (makes_knownOn b h.1).bind fun _ k => .pure ⟨(k.of h.2).bulk, l⟩
  · refine (makes_knownOn b fun _ _ => .int (signed_le _)).bind fun _ k => .pure ⟨(k.of fun p η r => ?_).bulk, l⟩
    have := index_lt r p.volume_pos; rw [← l] at this; simp [Nat.lt_one_iff.1 this]
  · exact many.bind fun _ h => (makes_knownOn b h.1).bind fun _ k => .pure ⟨(k.of h.2).bulk, l⟩
theorem makes_map (b : Bare (A ++ B)) {v : ℕ → ℕ} (k : x.axes = A ++ B ∧ x.parts = [] ∧ (∀ m ∈ x.masks, m = []) ∧ x.way = 0 ∧ x.beside = [] ∧
    x.onLimb = none ∧ x.reach = 92) {e} (m : x.kind = .map A.length e)
    (h : Proper (A ++ B) → ∀ η, InRange η → e ((A ++ B).map η) = if index B η = v (index A η) then 1 else 0) :
    Makes (Atom.numbered.V x) (Shows · (A ++ B) fun η => if index B η = v (index A η) then 1 else 0) := fun _ =>
  gives_numbered.mono fun y _ _ ⟨id, _, l, u⟩ => by
    obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := k; have p : Proper x.axes := ⟨l.1, k ▸ b, l.2.1⟩
    subst u
    exact ⟨k, fun θ => ⟨good_atom.2 ⟨Atom.V.good_iff.2 ⟨⟨p.1, fun v k => ⟨p.2.2 v k, (p.2.1 v k).2⟩, k2, k3, k4, k5, k6, fun z => absurd k1 z,
      fun θ θ' _ => funext fun _ => by simp only [atom_val_eq, m, Kind.V.val], by simp only [m, k]; exact oneHot_index (k ▸ p) (h (k ▸ p)),
      fun _ => by funext c is; simp only [Atom.V.core, m, atom_val_eq], nofun⟩, by simp [k1]⟩, fun v k => (p.2.1 v k).1⟩,
      fun η r => by rw [val_atom, atom_val_eq]; simp only [m, k]; exact h (k ▸ p) η r⟩⟩
theorem makes_mapOf' (b : Bare (A ++ B)) {values : List ℕ} : Makes (mapOf.V A B values) fun y =>
    Shows y (A ++ B) (fun η => if index B η = values.getD (index A η) 0 then 1 else 0) ∧ values.length = volume A ∧ ∀ i ∈ values, i < volume B := by
  refine .bind .require fun _ l => ?_
  have l : values.length = volume A ∧ ∀ i ∈ values, i < volume B := by simpa using l
  have lt (p : Proper (A ++ B)) {η} (r : InRange η) : index A η < volume A ∧ index B η < volume B := by
    have := p.volume_pos; rw [volume_append] at this; exact ⟨index_lt r (Nat.pos_of_mul_pos_right this), index_lt r (Nat.pos_of_mul_pos_left this)⟩
  have m : ∀ m ∈ (A ++ B).map (·.masks), m = [] := List.forall_mem_map.2 fun v k => (b v k).2
  obtain _ | ⟨z, _ | _⟩ := values
  on_goal 2 =>
    refine (makes_map b (v := ([z].getD · 0)) ⟨b.unmasked.bare, rfl, m, rfl, rfl, rfl, rfl⟩ rfl fun p η r => ?_).mono fun _ h => ⟨h, l⟩
    have := (lt p r).1; rw [← l.1] at this; simp [flat_map', Nat.lt_one_iff.1 this]
  all_goals
    refine makes_given_pick.bind fun y h => (makes_map b (v := (List.getD _ · 0)) ⟨b.unmasked.bare, rfl, m, rfl, rfl, rfl, rfl⟩ rfl fun p η r => ?_).mono fun _ h => ⟨h, l⟩
    simp [flat_map, flat_map', h _ (lt p r).1 _ (lt p r).2]
theorem makes_numbers (b : Bare A) {values : List ℤ} (_ : values.length = 1 → volume A = 1) (small : ∀ z ∈ values, |z| ≤ 2 ^ 126) :
    Makes (numbers.V A values) (Shows · A fun η => values.getD (index A η) 0) := (makes_numbers' b).mono fun _ h => h.1.of fun p _ r => by
  rw [signed_of (small _ (by simp [h.2, index_lt r p.volume_pos]))]
theorem makes_mapOf (b : Bare (A ++ B)) {values : List ℕ} (_ : values.length = volume A) :
    Makes (mapOf.V A B values) (Shows · (A ++ B) fun η => if index B η = values.getD (index A η) 0 then 1 else 0) :=
  (makes_mapOf' b).mono fun _ => And.left
/-- The entries of a public tensor's array. -/
theorem array_val (h : Has a θ f) (p : Bare A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A)
    (k : AllShown ((a.terms.flatMap (expanded.V · A)).flatMap (·.factors))) (r : InRange η) : (Tensor.array.V a A).entry (A.map η) = f η := by
  have e : (A.zip (A.map η)).map (·.1) = A := List.map_fst_zip (by simp)
  simp only [Tensor.array.V, p.unmasked.bare, under_eq p.unmasked]
  rw [← h.sumVal p s r, sumVal_eq, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine congrArg _ (List.map_congr_left fun t m => ?_)
  obtain ⟨G, v⟩ := expanded_parts (free := A) (h.1.terms t m)
  rw [← v θ η r, ← sumVal_assign (ξ := η), sumVal_eq]
  exact congrArg _ (List.map_congr_left fun u l => by rw [value_eq (θ := θ) (η := η) (G u l)
    fun _ y => k _ (List.mem_flatMap.2 ⟨u, List.mem_flatMap.2 ⟨t, m, l⟩, y⟩), e])
end Readable.Direct.Mod
