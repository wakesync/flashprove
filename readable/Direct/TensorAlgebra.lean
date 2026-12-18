-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The values of public tensors, of stored ones, and of parts. -/
import Direct.TensorForms
noncomputable section
namespace Readable
open Direct Finset TermOf
local notation "𝔽" => Direct.F
variable [Setting] {θ : Tabs 𝔽} {η : Place} {a : Tensor.V} {A B : Axes} {n : ℕ} {x : Atom.V} {f : Place → 𝔽}
theorem makes_given_dense {shape l} : Makes (V.given shape (.dense l)) fun y =>
    y.shape = shape ∧ ∀ is, KL.In is (tops shape) → y is = l.getD (KL.flat (tops shape) is) 0 :=
  Makes.given.mono fun y h => ⟨h.1, fun is k => by simp only [h.2, listed, datumOf, KL.Bridge.Datum.val, k, if_true]⟩
theorem makes_given_pick {m l} : Makes (V.given [n, m] (.pick l)) fun y => ∀ i < n, ∀ j < m, y [i, j] = if j = l.getD i 0 then 1 else 0 :=
  Makes.given.mono fun y h i a j b => by
    simp [h.2, listed, datumOf, KL.Bridge.Datum.val, KL.In, tops, KL.flat, KL.volume, Nat.le_sub_one_of_lt, a, b]
omit [Setting] in
theorem exists_place (d : A.Nodup) {is} (h : List.Forall₂ (· < ·) is (sizes A)) : ∃ η, InRange η ∧ is = A.map η := by
  induction A generalizing is with
  | nil => exact ⟨0, .zero, by simpa [sizes] using h⟩
  | cons v A ih =>
    obtain ⟨k, d⟩ := List.nodup_cons.1 d
    obtain _ | ⟨l, h⟩ := h
    obtain ⟨η, r, rfl⟩ := ih d h
    exact ⟨_, r.update l, by simpa using fun w m => (Function.update_of_ne (by rintro rfl; exact k m) ..).symm⟩
omit [Setting] in
/-- A map, which reads the indices on both runs of axes. -/
theorem oneHot_index (p : Proper (A ++ B)) {e : Values} {v : ℕ → ℕ} (h : ∀ η, InRange η → e ((A ++ B).map η) = if index B η = v (index A η) then 1 else 0) :
    OneHot A.length (sizes (A ++ B)) e := fun is js a b k => by
  obtain ⟨η, r, rfl⟩ := exists_place p.1 a; obtain ⟨ξ, s, rfl⟩ := exists_place p.1 b
  have k : ∀ w ∈ A, η w = ξ w := by simpa using k
  have q := (p.of_sub (List.nodup_append.1 p.1).2.1 (List.subset_append_right ..)).volume_pos
  rw [h η r, h ξ s, ← index_congr k]
  by_cases u : ∀ w ∈ B, η w = ξ w
  · rw [if_pos (List.map_congr_left (List.forall_mem_append.2 ⟨k, u⟩)), ← index_congr u]; split <;> simp
  · rw [if_neg (c := _ = List.map ξ _) fun z => u (List.forall_mem_append.1 (List.map_inj_left.1 z)).2]
    split_ifs with y z; exacts [absurd (index_inj r s q (y.trans z.symm)) u, by simp, by simp, by simp]
omit [Setting] in
theorem index_bare : index (bare A) η = index A (fun v => η { v with masks := [] }) := (index_map ({ · with masks := [] }) fun _ _ => rfl).1
theorem flat_unmasked {is} : flat.V (bare A) is = flat.V A is := by simp [flat.V]
/-- The entry n on these axes. -/
def entryAt (A : Axes) (n : ℕ) : Atom.V := Atom.laid.V { (default : Atom.V) with
  id := 2 ^ 62 + n, name := "map", axes := A, kind := .map 0 fun is => if flat.V A is = n then 1 else 0 }
theorem fix_eq : Tensor.fix.V a A n = Tensor.summed.V (entryAt A n * a) (bare A) := summed_bare
theorem val_entryAt (p : Proper (bare A)) (u : Fitted A) : Val (entryAt A n) θ fun η => ind (Alive A η) * if index (bare A) η = n then 1 else 0 := by
  refine Val.atom (x := entryAt A n) p rfl (fun w => ⟨p.1, w, by simpa [entryAt, Atom.laid.V, Atom.sized.V], rfl, le_rfl, fun h => absurd rfl h,
    fun θ θ' _ => funext fun _ => by simp only [atom_val_eq, entryAt, Atom.laid.V, Kind.V.val],
    oneHot_index (A := []) (B := bare A) (v := fun _ => n) p fun η _ => by simp [← flat_map', flat_unmasked],
    fun h => absurd rfl h, fun _ => by simp [entryAt, Atom.laid.V, flat_unmasked]⟩) nofun nofun fun η _ => ?_
  rw [opened_true (by simp [entryAt, Atom.laid.V, Kind.V.Whole])]; simp only [entryAt, Atom.laid.V, Atom.sized.V, Kind.V.val, ← flat_map', flat_unmasked, masked_bare]; rfl
theorem bears_fix (h : a.Fair) (p : Proper (bare A)) (u : Fitted A) {v m} : (Tensor.fix.V a A n).Bears v m ↔ a.Bears v m ∧ v ∉ bare A := by
  have k := (val_entryAt (θ := 0) (n := n) p u).1
  rw [fix_eq, bears_summed p.2.1]
  exact and_congr_left fun o => ⟨fun b => (bears_mul k h b).resolve_left fun b => o (b.mem k), fun b => (b.mul h k nofun (.inr rfl)).2⟩
theorem Val.fix (h : Val a θ f) (p : Proper (bare A)) (u : Fitted A) :
    Val (Tensor.fix.V a A n) θ (sumOn (bare A) fun η => if index (bare A) η = n then ind (Alive A η) * f η else 0) := by
  have k := (val_entryAt (n := n) p u).mul' h (.inl rfl)
  refine fix_eq ▸ (k.summed' p.1 p.2.1 fun η r v i big m s => k.dead r s.1.1 big fun y j => s.2 y j ?_).congr (by simp)
  have e : Readable.united (entryAt A n) a (entryAt A n) = entryAt A n := if_neg (·.2.1 rfl)
  obtain ⟨_, _, _, ⟨x, -⟩ | ⟨-, x⟩, -⟩ | q := mul_cases (entryAt A n) a
  · simp [Tensor.form?.V, entryAt, Atom.laid.V] at x
  · exact absurd (axes_of_number x) (List.ne_nil_of_mem i)
  rw [q, e, List.flatMap_singleton] at j; obtain ⟨_, -, rfl⟩ := List.mem_map.1 j; exact mem_vars.2 ⟨_, .head _, i⟩
theorem Has.fix (h : Has a θ f) (p : Proper A) : Has (Tensor.fix.V a A n) θ (sumOn A fun η => if index A η = n then f η else 0) :=
  have u := p.2.1.unmasked; have q := u.bare.symm ▸ p
  ((h.val.fix q u.fitted).congr (by simp [u.bare, u.alive])).has fun v m k => h.1.plain v m ((bears_fix h.1.1 q u.fitted).1 k).1
theorem mem_fix' {v} : v ∈ (Tensor.fix.V a A n).axes ↔ v ∈ a.axes ∧ v ∉ bare A := by
  simp +contextual [Tensor.fix.V, Tensor.summed.V, mem_mul, Atom.laid.V]
theorem mem_fix (p : Bare A) {v} : v ∈ (Tensor.fix.V a A n).axes ↔ v ∈ a.axes ∧ v ∉ A := by rw [mem_fix', p.unmasked.bare]
theorem axes_named (p : Bare A) {name stored} : (Tensor.named.V a name A stored).axes = A := p.unmasked.bare

/-- An atom on the axes A with their masks. -/
def Bordered (x : Atom.V) (A : Axes) : Prop := (x.axes = bare A ∧ Proper (bare A)) ∧ Atom.sized.V x = A ∧ ¬x.Numbers
theorem Bordered.bears (h : Bordered x A) {v m} : (x : Tensor.V).Bears v m ↔ Bounds' A v m := by rw [bears_atom (h.1.1 ▸ h.1.2), h.2.1, and_iff_right h.2.2]
theorem Bordered.shares (h : Bordered x A) {v m} (k : Bounds' A v m) : (x : Tensor.V).Shares v m :=
  let ⟨z, _, i, j⟩ := h.bears.2 k; ⟨⟨z, _, i, j⟩, fun _ l _ => (List.mem_singleton.1 l).symm ▸ List.mem_singleton.1 i ▸ j⟩
theorem Bordered.lit (h : Bordered x A) : (x : Tensor.V).Lit η ↔ Alive A η := by simp only [Tensor.V.Lit, h.bears, alive_iff]
theorem Bordered.on (h : Bordered x A) {p : Place → Prop} (k : Val x θ fun η => ind (p η) * f η) (e : ∀ η, Alive A η → p η) : HasOn (Alive A) x θ f :=
  k.on fun η _ l => ⟨h.lit.2 l, by rw [ind_pos (e η l), one_mul]⟩
theorem Bordered.has (h : Bordered x A) (u : Unmasked A) {p : Place → Prop} (k : Val x θ fun η => ind (p η) * f η) (e : ∀ η, Alive A η → p η) : Has x θ f :=
  ((h.on k e).mono fun _ _ _ => ⟨u.alive, rfl⟩).has fun _ _ b => u.bounds (h.bears.1 b)
theorem val_weight {c part rows line} (p : Proper x.axes) (k : x.kind = .weight c part rows line) (r : c ∈ x.reads) (t : x.tag.number = none)
    (h : x.parts = [] ∧ Fitted (Atom.sized.V x) ∧ x.beside = [] ∧ x.onLimb = none ∧ x.reach ≤ 92) :
    Bordered x (Atom.sized.V x) ∧ Val x θ fun η => ind (Alive (Atom.sized.V x) η) * θ c [part, index x.axes η] :=
  let ⟨a, b, d, e, f⟩ := h; have q : x.axes = bare (Atom.sized.V x) := (bare_masked.trans p.2.1.unmasked.bare).symm
  ⟨⟨⟨q, q ▸ p⟩, rfl, by simp [Atom.V.Numbers, k]⟩, Val.atom p rfl (fun u => ⟨p.1, u, b, e, f, fun z => absurd a z, fun θ θ' z => funext fun _ => by
    simp only [atom_val_eq, k, Kind.V.val, z _ r], by simp only [k], fun z => absurd t z, fun _ => by simp only [k]⟩) (by simp [a]) (by simp [d])
    fun η _ => by simp only [k, Kind.V.val, flat_map', Kind.V.Whole, opened_true]⟩
theorem has_weight {c part rows line} (p : Proper x.axes) (k : x.kind = .weight c part rows line) (r : c ∈ x.reads) (t : x.tag.number = none)
    (h : x.parts = [] ∧ (∀ m ∈ x.masks, m = []) ∧ x.way = 0 ∧ x.beside = [] ∧ x.onLimb = none ∧ x.reach = 92) :
    Has x θ fun η => θ c [part, index x.axes η] :=
  let ⟨a, b, _, d, e, f⟩ := h; have u := unmasked_masked b; have q := val_weight (θ := θ) p k r t ⟨a, u.fitted, d, e, f.le⟩; q.1.has u q.2 fun _ => id
theorem gives_tagged : Gives (Atom.tagged.V x) n fun y n' => ∃ id, n ≤ id ∧ id < n' ∧ y = { x with tag := ⟨some id, x.core⟩ } :=
  .bind (.bind .fresh fun id _ _ h => .pure (Q := fun y n' => ∃ id, n ≤ id ∧ id < n' ∧ y = TagV.mk (some id) x.core) ⟨id, h.1, h.2, rfl⟩)
    fun _ _ _ ⟨id, a, b, e⟩ => .pure ⟨id, a, b, e ▸ rfl⟩
theorem gives_numbered : Gives (Atom.numbered.V x) n fun y n' => ∃ id, (n ≤ id ∧ id < n') ∧
    (x.axes.Nodup ∧ (∀ v ∈ x.axes, 0 < v.size) ∧ ∀ i ∈ x.reads, i < id) ∧ y = { x with id, tag := ⟨some id, x.core⟩ } :=
  .bind gives_tagged fun _ _ _ ⟨id, a, b, e⟩ => .bind .require fun _ _ le h => .pure ⟨id, ⟨a, b.trans_le le⟩, by simpa [e] using h, e ▸ rfl⟩
theorem gives_stored' {name} (u : Fitted A) : Gives (stored.V name a A) n fun x n' => Bordered x A ∧ (∀ i ∈ x.reads, i < n') ∧
    (∃ id tag, x = { Tensor.named.V a name A true with id, tag }) ∧ ∀ θ f, Val a θ f → Val x θ fun η => ind (Alive (many A) η) * f η :=
  .bind .require fun _ _ _ h => gives_numbered.mono fun y _ _ ⟨id, lt, k, e⟩ => by
    simp only [within, decide_eq_true_eq, List.all_eq_true, List.mem_filter, and_imp] at h
    have p : Proper (bare A) := ⟨k.1, bare_bare' h.2, k.2.1⟩
    exact e ▸ ⟨⟨⟨rfl, p⟩, masked_bare, nofun⟩, fun i m => (k.2.2 i m).trans lt.2, ⟨_, _, rfl⟩, fun θ f g => val_named g p u h.1 (fun _ => rfl) nofun⟩
theorem gives_stored {name} (b : Bare A) : Gives (stored.V name a A) n fun x n' =>
    (x.axes = A ∧ Proper A) ∧ (∀ i ∈ x.reads, i < n') ∧ ∀ θ f, Has a θ f → Has x θ f := (gives_stored' b.unmasked.fitted).mono
  fun _ _ _ ⟨h, r, _, k⟩ => ⟨b.unmasked.bare ▸ h.1, r, fun θ f g => h.has b.unmasked (k θ f g.val) fun _ => .many⟩
/-- A public tensor on axes with masks. -/
def ShowsOn (x : Atom.V) (A : Axes) (f : Place → 𝔽) : Prop := (Bordered x A ∧ x.reads = []) ∧ ∀ θ, Val x θ fun η => ind (Alive A η) * f η
theorem ShowsOn.on (h : ShowsOn x A f) : HasOn (Alive A) x θ f := h.1.1.on (h.2 θ) fun _ => id
theorem ShowsOn.of {g} (h : ShowsOn x A f) (e : Proper (bare A) → ∀ η, InRange η → f η = g η) : ShowsOn x A g :=
  ⟨h.1, fun θ => (h.2 θ).congr fun η r => congrArg _ (e h.1.1.1.2 η r)⟩
theorem Val.bulk (h : Val x θ f) : Val ({ x with bulk := n } : Atom.V) θ f := by
  have e θ : Atom.V.val θ { x with bulk := n } = x.val θ := funext fun _ => atom_val_eq.trans (atom_val_eq (a := x)).symm
  obtain ⟨G, c⟩ := fair_atom.1 h.1; obtain ⟨F, G⟩ := Atom.V.good_iff.1 G
  refine ⟨fair_atom.2 ⟨Atom.V.good_iff.2 ⟨{ F with
    parts := by simp only [e]; exact F.parts, reads := by simpa only [e] using F.reads, kind := ?_
    tagged := fun z => (F.tagged z).trans (by funext c; simp only [Atom.V.core, e]) }, G⟩, c⟩, fun η r => by rw [val_atom, e, ← h.2 η r, val_atom]⟩
  have := F.kind; dsimp only; generalize x.kind = k at *; cases k <;> first | exact this | exact ⟨this.1, this.2.1, fun w e => { this.2.2 w e with }⟩
theorem ShowsOn.bulk (h : ShowsOn x A f) : ShowsOn { x with bulk := n } A f := ⟨h.1, fun θ => (h.2 θ).bulk⟩
/-- Variables with masks that fit. -/
def Sized (A : Axes) : Prop := Fitted A ∧ ∀ v ∈ A, v.copy = 0
theorem Direct.Bare.sized (b : Bare A) : Sized A := ⟨b.unmasked.fitted, fun v m => (b v m).1⟩
theorem showsOn_known {e} (G : x.Good) (b : Sized A) (s : Atom.sized.V x = A) (k : x.kind = .known e) (r : x.reads = []) (o : x.name ≠ "masks")
    (w : x.name ≠ "ones" ∨ ∀ v ∈ A, 1 < v.size ∨ v.masks = []) : ShowsOn x A fun η => e ((bare A).map η) := by
  have q : x.axes = bare A := s ▸ G.fine.bare.symm
  have F := fair_atom.2 ⟨G, fun v m => (bare_bare' b.2 v (q ▸ m)).1⟩
  refine ⟨⟨⟨⟨q, q ▸ F.axes⟩, s, fun n => o n.1⟩, r⟩, fun θ => ⟨F, fun η _ => ?_⟩⟩
  rw [val_atom, atom_val_eq, k, show masked _ _ = A from s, q, Kind.V.Whole, w.elim opened_true opened_iff]; rfl
theorem showsOn_knownOn (b : Sized A) {entry} : Makes (knownOn.V A entry "public") (ShowsOn · A fun η => entry ((bare A).map η)) :=
  (makes_sized b.1).mono fun _ ⟨G, _, k, r, _, s, o, _⟩ => showsOn_known G b s k r (by simp [o]) (.inl (by simp [o]))
theorem showsOn_vectorOn (b : Sized A) {entry} : Makes (vectorOn.V A entry) (ShowsOn · A fun η => entry (index (bare A) η)) :=
  (showsOn_knownOn b).mono fun _ h => h.of fun _ _ _ => congrArg entry (flat_unmasked.symm.trans flat_map')
/-- A public tensor on these axes. -/
def Shows (x : Atom.V) (A : Axes) (f : Place → 𝔽) : Prop := x.axes = A ∧ ∀ θ, Has x θ f
theorem Shows.proper (h : Shows x A f) : Proper A := h.1 ▸ (h.2 0).1.axes
theorem Shows.of {g} (h : Shows x A f) (e : Proper A → ∀ η, InRange η → f η = g η) : Shows x A g := ⟨h.1, fun θ => (h.2 θ).congr (e h.proper)⟩
theorem ShowsOn.shows (h : ShowsOn x A f) (b : Bare A) : Shows x A f := ⟨h.1.1.1.1.trans b.unmasked.bare, fun θ => h.1.1.has b.unmasked (h.2 θ) fun _ => id⟩
theorem Shows.bulk (h : Shows x A f) : Shows { x with bulk := n } A f := ⟨h.1, fun θ => (h.2 θ).val.bulk.has fun v m k =>
  (h.2 θ).1.plain v m ((bears_single (h.2 θ).1.axes).2 ((bears_single (h.2 θ).1.axes).1 k :))⟩
theorem makes_knownOn (b : Bare A) {entry name} : Makes (knownOn.V A entry name) (Shows · A fun η => entry (A.map η)) :=
  (makes_known b.unmasked).mono fun y ⟨G, e, _, _, s, _, k⟩ =>
    ⟨e, fun θ => ⟨good_atom.2 ⟨G, fun v m => (b v (e ▸ m)).1, .inr (s ▸ b.unmasked)⟩, fun η _ => by rw [val_atom, k, e]⟩⟩
theorem makes_vectorOn (b : Bare A) {entry} : Makes (vectorOn.V A entry) (Shows · A fun η => entry (index A η)) :=
  (makes_knownOn b).mono fun _ h => h.of fun _ _ _ => congrArg entry flat_map'
omit [Setting] in
theorem cast_signed (z : ℤ) : (signed z : 𝔽) = z := by simp [signed, ZMod.intCast_mod]
omit [Setting] in
theorem in_sizes (p : ∀ v ∈ A, 0 < v.size) (r : InRange η) : KL.In (A.map η) (tops (sizes A)) ∧
    KL.flat (tops (sizes A)) (A.map η) = index A η ∧ KL.volume (tops (sizes A)) = volume A := by
  induction A with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons v A ih =>
    obtain ⟨a, b, c⟩ := ih fun w m => p w (by simp [m]); have q := p v (by simp)
    refine ⟨.cons (Nat.le_sub_one_of_lt (r v q)) a, ?_, ?_⟩
    · simp only [index, ← b, ← c]; simp [KL.flat, tops, sizes, mul_comm]
    · rw [volume_cons, ← c]; simp [KL.volume, tops, sizes, Nat.sub_add_cancel q]
theorem showsOn_numbers (b : Sized A) {values : List ℤ} :
    Makes (numbers.V A values) fun y => ShowsOn y A (fun η => values.getD (index (bare A) η) 0) ∧ values.length = volume A := by
  refine .bind .require fun _ l => ?_
  have l : values.length = volume A := by simpa using l
  have dense : Makes (dense.V (sizes A) values) fun y => Proper (bare A) → ∀ η, InRange η → y ((bare A).map η) = values.getD (index (bare A) η) 0 :=
    makes_given_dense.mono fun y h p η r => by
      have := index_lt r p.volume_pos; rw [← sizes_bare] at h; rw [h.2 _ (in_sizes p.2.2 r).1, (in_sizes p.2.2 r).2.1]
      simp [cast_signed, l, volume_bare ▸ this]
  obtain _ | ⟨z, _ | _⟩ := values
  · exact dense.bind fun _ h => (showsOn_knownOn b).bind fun _ k => .pure ⟨(k.of h).bulk, l⟩
  · refine (showsOn_knownOn b).bind fun _ k => .pure ⟨(k.of fun p η r => ?_).bulk, l⟩
    have := index_lt r p.volume_pos; rw [volume_bare, ← l] at this; simp [cast_signed, Nat.lt_one_iff.1 this]
  · exact dense.bind fun _ h => (showsOn_knownOn b).bind fun _ k => .pure ⟨(k.of h).bulk, l⟩
theorem makes_numbers' (b : Bare A) {values : List ℤ} :
    Makes (numbers.V A values) fun y => Shows y A (fun η => values.getD (index A η) 0) ∧ values.length = volume A :=
  (showsOn_numbers b.sized).mono fun _ => .imp_left fun h => by simpa only [b.unmasked.bare] using h.shows b
theorem val_map (b : Bare (A ++ B)) {v : ℕ → ℕ} (k : x.axes = A ++ B ∧ x.parts = [] ∧ Fitted (Atom.sized.V x) ∧ x.beside = [] ∧
    x.onLimb = none ∧ x.reach ≤ 92) {e} (m : x.kind = .map A.length e)
    (h : Proper (A ++ B) → ∀ η, InRange η → e ((A ++ B).map η) = if index B η = v (index A η) then 1 else 0) :
    Makes (Atom.numbered.V x) fun y => (Bordered y (Atom.sized.V x) ∧ y.reads = x.reads) ∧ ∀ θ, Val y θ fun η =>
      ind (Opened (x.name ≠ "ones") (Atom.sized.V x) ((bare (Atom.sized.V x)).map η)) * if index B η = v (index A η) then 1 else 0 := fun _ =>
  gives_numbered.mono fun y _ _ ⟨id, _, l, u⟩ => by
    obtain ⟨k, k1, k2, k4, k5, k6⟩ := k; have p : Proper x.axes := ⟨l.1, k ▸ b, l.2.1⟩
    have q : x.axes = bare (Atom.sized.V x) := (bare_masked.trans p.2.1.unmasked.bare).symm
    subst u
    exact ⟨⟨⟨⟨q, q ▸ p⟩, rfl, by simp [Atom.V.Numbers, m]⟩, rfl⟩, fun θ => Val.atom p rfl (fun w => ⟨p.1, w, k2, k5, k6, fun z => absurd k1 z,
      fun θ θ' _ => funext fun _ => by simp only [atom_val_eq, m, Kind.V.val], by simp only [m, k]; exact oneHot_index (k ▸ p) (h (k ▸ p)),
      fun _ => by funext c is; simp only [Atom.V.core, m, atom_val_eq], nofun⟩) (by simp [k1]) (by simp [k4])
      fun η r => by rw [← h (k ▸ p) η r, ← k]; simp only [m]; rfl⟩
theorem makes_map (b : Bare (A ++ B)) {v : ℕ → ℕ} (k : x.axes = A ++ B ∧ x.parts = [] ∧ (∀ m ∈ x.masks, m = []) ∧ x.way = 0 ∧ x.beside = [] ∧
    x.onLimb = none ∧ x.reach = 92) {e} (m : x.kind = .map A.length e)
    (h : Proper (A ++ B) → ∀ η, InRange η → e ((A ++ B).map η) = if index B η = v (index A η) then 1 else 0) :
    Makes (Atom.numbered.V x) (Shows · (A ++ B) fun η => if index B η = v (index A η) then 1 else 0) :=
  let ⟨k, k1, k2, _, k4, k5, k6⟩ := k; have u := unmasked_masked k2
  (val_map b ⟨k, k1, u.fitted, k4, k5, k6.le⟩ m h).mono fun _ ⟨p, q⟩ =>
    ⟨p.1.1.1.trans (bare_masked.trans (k ▸ b.unmasked.bare)), fun θ => p.1.has u (q θ) fun _ _ => u.opened⟩
theorem showsOn_mapOf (b : Sized (A ++ B)) {values : List ℕ} : Makes (mapOf.V A B values) fun y => ShowsOn y (A ++ B)
    (fun η => if index (bare B) η = values.getD (index (bare A) η) 0 then 1 else 0) ∧ values.length = volume A ∧ ∀ i ∈ values, i < volume B := by
  refine .bind .require fun _ l => ?_
  have l : values.length = volume A ∧ ∀ i ∈ values, i < volume B := by simpa using l
  have lt (p : Proper (bare A ++ bare B)) {η} (r : InRange η) : index (bare A) η < volume A ∧ index (bare B) η < volume B := by
    have := p.volume_pos; rw [volume_append] at this
    exact ⟨volume_bare ▸ index_lt r (Nat.pos_of_mul_pos_right this), volume_bare ▸ index_lt r (Nat.pos_of_mul_pos_left this)⟩
  have key {e : ℕ → ℕ → 𝔽} (h : ∀ i < volume A, ∀ j < volume B, e i j = if j = values.getD i 0 then 1 else 0) := (val_map (v := (values.getD · 0))
    (x := Atom.laid.V { (default : Atom.V) with name := "map", axes := A ++ B, kind := .map A.length fun is => e (flat.V A is) (flat.V B (is.drop A.length)) })
    (bare_append ▸ bare_bare' b.2) ⟨bare_append, rfl, (congrArg Fitted masked_bare).mpr b.1, rfl, rfl, le_rfl⟩ (by rw [length_bare]; rfl) fun p η r => by
      rw [← h _ (lt p r).1 _ (lt p r).2, ← flat_unmasked, ← flat_unmasked (A := B), ← length_bare]; simp [flat_map, flat_map', -length_bare]).mono
    fun y q => And.intro (show ShowsOn y (A ++ B) _ by simp only [Atom.laid.V, Atom.sized.V, masked_bare, opened_true (show "map" ≠ "ones" by simp)] at q; exact q) l
  obtain _ | ⟨z, _ | _⟩ := values
  on_goal 2 => exact key (e := fun _ j => if j = z then 1 else 0) fun i h => by rw [← l.1] at h; simp [Nat.lt_one_iff.1 h]
  all_goals exact makes_given_pick.bind fun y h => key (e := fun i j => y [i, j]) (by simpa using h)
theorem makes_mapOf' (b : Bare (A ++ B)) {values : List ℕ} : Makes (mapOf.V A B values) fun y =>
    Shows y (A ++ B) (fun η => if index B η = values.getD (index A η) 0 then 1 else 0) ∧ values.length = volume A ∧ ∀ i ∈ values, i < volume B :=
  have u := List.forall_mem_append.1 b.unmasked
  (showsOn_mapOf b.sized).mono fun _ => .imp_left fun h => by simpa only [Unmasked.bare u.1, Unmasked.bare u.2] using h.shows b
theorem makes_numbers (b : Bare A) {values : List ℤ} (_ : values.length = 1 → volume A = 1) :
    Makes (numbers.V A values) (Shows · A fun η => values.getD (index A η) 0) := (makes_numbers' b).mono fun _ => And.left
theorem makes_mapOf (b : Bare (A ++ B)) {values : List ℕ} (_ : values.length = volume A) :
    Makes (mapOf.V A B values) (Shows · (A ++ B) fun η => if index B η = values.getD (index A η) 0 then 1 else 0) :=
  (makes_mapOf' b).mono fun _ => And.left
/-- The entries of a public tensor's array. -/
theorem array_val' (h : Val a θ f) (p : Sized A) (pos : ∀ v ∈ A, 0 < v.size) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ bare A)
    (k : AllShown ((a.terms.flatMap (expanded.V · (bare A))).flatMap (·.factors))) (r : InRange η) :
    (Tensor.array.V a A).entry ((bare A).map η) = ind (Alive A η) * f η := by
  simp only [Tensor.array.V]
  rw [← h.sumVal (bare_bare' p.2) s r, sumVal_eq, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun t m => ?_)
  obtain ⟨G, v⟩ := expanded_parts (free := bare A) (h.1.terms t m)
  rw [← v θ η r, sumVal_eq, ← List.sum_map_mul_left]
  exact congrArg _ (List.map_congr_left fun u l => value_under (G u l)
    (fun _ y => k _ (List.mem_flatMap.2 ⟨u, List.mem_flatMap.2 ⟨t, m, l⟩, y⟩)) p.1 pos r)
theorem array_val (h : Has a θ f) (p : Proper A) (s : ∀ v ∈ a.axes, v.size ≠ 1 → v ∈ A)
    (k : AllShown ((a.terms.flatMap (expanded.V · A)).flatMap (·.factors))) (r : InRange η) : (Tensor.array.V a A).entry (A.map η) = f η := by
  have u := p.2.1.unmasked
  simpa [u.bare, u.alive] using array_val' h.val p.2.1.sized p.2.2 (u.bare.symm ▸ s) (u.bare.symm ▸ k) r
end Readable
