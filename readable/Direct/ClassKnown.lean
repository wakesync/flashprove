-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Words and weights of a class, on the variables of its rules. -/
import Direct.ClassAsks
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open KL.Menu (Depth)
local notation "𝔽" => Direct.F
theorem backwards_append (a b : String) : backwards (a ++ "/" ++ b) = backwards b ++ backwards a := by
  simp [backwards, cutAt, List.splitOnP_append_cons]
variable [Setting] {c : Scene} {A : Axes} {W : KL.Spec.World} {name key : String} {n : Nm} {N : Knows} {us : List Label}
abbrev Reads (W : KL.Spec.World) (n : Nm) (r : Reading) : Prop := r.Holds wordOf (W n)
abbrev Small (W : KL.Spec.World) : Prop := ∀ n l, 2 * |W n l| < prime
/-- Words keep their ranges. -/
def Keeps (name : String) (n : ℕ) : Prop := ∀ j < n, Among (wordRange name).1 (wordRange name).2 (wordOf name j)

/-! ## Scenes from tables -/
/-- A variable with its axes. One of them leads, and may have a mask, by its name and as the rules have it. -/
structure Row where
  (var : Var) (lead : Axis) (post : Axes := []) (mask : Option (String × Nm) := none) (pre : Axes := [])
def switchMask (name : String) (n : ℕ) : Mask := let m := Readable.maskNamed name 1; switchOf ⟨name, m, default⟩ n
section
variable (rows : List Row) (sw : List (String × Nm))
def rowOf (n : ℕ) : Row := (rows.find? (·.var.name = n)).getD ⟨⟨0, n⟩, axis "" 2, [], none, []⟩
/-- Switches count from 1. -/
def gating : Gating where
  D := rows.map fun r => (r.var, r.pre ++ r.lead :: r.post)
  has u := let r := rowOf rows u.1; 1 < r.lead.size ∧ if u.2 = 0 then r.mask.isSome else u.2 ≤ sw.length
  lead n := (rowOf rows n).lead
  mask u := let r := rowOf rows u.1; match u.2 with
    | 0 => Readable.maskNamed (r.mask.elim "" (·.1)) r.lead.size | j + 1 => switchMask (sw[j]?.elim "" (·.1)) r.lead.size
  ex u := let r := rowOf rows u.1; match u.2 with
    | 0 => r.mask.elim 1 (.leaf ·.2 [.on [r.var]]) | j + 1 => sw[j]?.elim 1 (.leaf ·.2 [.num 0])
def rowsOk : Bool := let D := (gating rows []).D
  (D.map (·.1.name)).Nodup ∧ D.axes.Nodup ∧ (∀ a ∈ D.axes, a.copy = 0 ∧ a.masks = []) ∧ ∀ q ∈ D, volume q.2 = q.1.top + 1
def Bounding : Prop := (∀ r ∈ rows, ∀ m ∈ r.mask, Bound m.1 r.lead.size) ∧ ∀ s ∈ sw, Bound s.1 1
def Reading' (W : KL.Spec.World) : Prop := Small W ∧ (∀ r ∈ rows, ∀ m ∈ r.mask, Reads W m.2 (.cycle ("mask/" ++ m.1) (volume r.pre) r.lead.size (volume r.post))) ∧
  ∀ s ∈ sw, Reads W s.2 (.flat ("mask/" ++ s.1) [1])
variable {rows sw}
theorem rowOf_is (n) : (rowOf rows n).var.name = n ∧ ∀ x ∈ (rowOf rows n).mask, rowOf rows n ∈ rows := by
  unfold rowOf; cases e : rows.find? _; exacts [⟨rfl, nofun⟩, ⟨by simpa using List.find?_some e, fun _ _ => List.mem_of_find?_eq_some e⟩]
theorem rowOf_mem (ok : rowsOk rows) {r} (m : r ∈ rows) : rowOf rows r.var.name = r := by
  unfold rowOf; cases e : rows.find? _; · simpa using List.find?_eq_none.1 e r m
  exact List.inj_on_of_nodup_map (List.map_map ▸ (of_decide_eq_true ok).1) (List.mem_of_find?_eq_some e) m (by simpa using List.find?_some e)
theorem has_cases {n j} (h : (gating rows sw).has (n, j)) :
    (j = 0 ∧ ∃ x, (rowOf rows n).mask = some x ∧ rowOf rows n ∈ rows) ∨ ∃ i x, j = i + 1 ∧ sw[i]? = some x := by
  have := (of_decide_eq_true h).2
  cases j; · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 this; exact .inl ⟨rfl, x, e, (rowOf_is n).2 x e⟩
  exact .inr ⟨_, _, rfl, List.getElem?_eq_getElem (by simpa using this)⟩
theorem Bound.switch (h : Bound name 1) (n) : (switchMask name n).Fits n ∧ ∀ i, (switchMask name n).On i ↔ Lit name 0 := h.fits.switched one_pos rfl
omit [Setting] in
theorem bit_of {x : ℤ} {p} (s : 2 * |x| < KL.Spec.prime) (e : (x : 𝔽) = ind p) : (x = 0 ∨ x = 1) ∧ (p ↔ x = 1) := by
  by_cases c : p
  · simp [c, eq_of_small (cast_eq.1 (by simpa [c] using e : (x : 𝔽) = (1 : ℤ))) s (by simp)]
  · simp [c, eq_of_small (cast_eq.1 (by simpa [c] using e : (x : 𝔽) = (0 : ℤ))) s (by simp)]
theorem Reads.first (h : Reads W n (.flat name [1])) : (W n [0] : 𝔽) = wordOf name 0 := h [0] (.cons one_pos .nil)
theorem gating_valid (ok : rowsOk rows) (b : Bounding rows sw) : (gating rows sw).Valid := by
  obtain ⟨a, p, q, r⟩ := of_decide_eq_true ok
  refine ⟨⟨.of_map (·.name) (by rwa [List.map_map]), p, q, r⟩, a, List.forall_mem_map.2 fun x m j h => ⟨?_, (of_decide_eq_true h).1⟩, fun ⟨n, j⟩ v m => ?_,
    fun ⟨_, j⟩ ⟨_, _⟩ h e => by cases e; cases j; exacts [(nomatch h), rfl], fun ⟨n, j⟩ h => ?_⟩
  · simp [gating, rowOf_mem ok m]
  · cases j <;> simp only [gating] at m
    · cases e : (rowOf rows n).mask <;> rw [e] at m; exacts [(nomatch m), List.mem_singleton.1 m ▸ (rowOf_is n).1]
    · rename_i j; cases e : sw[j]? <;> rw [e] at m <;> cases m
  obtain ⟨rfl, x, e, m⟩ | ⟨j, x, rfl, e⟩ := has_cases h <;> simp only [gating, e]
  exacts [(b.1 _ m x e).fits, ((b.2 x (List.mem_of_getElem? e)).switch _).1]
theorem gating_right (ok : rowsOk rows) (b : Bounding rows sw) (h : Reading' rows sw W) : (gating rows sw).Right W := by
  have sw' {j : ℕ} {x} (e : sw[j]? = some x) := have m := List.mem_of_getElem? e; bit_of (h.1 ..) ((h.2.2 x m).first.trans ((b.2 x m).word one_pos))
  have own {r x e} (m : r ∈ rows) (y : r.mask = some x) (big : 1 < r.lead.size) (he : Ok e) := bit_of (h.1 ..) ((h.2.1 r m x y (e r.var) (by
    have := (of_decide_eq_true ok).2.2.2 _ (List.mem_map_of_mem m); have := he r.var; simp [mul_assoc] at *; omega)).trans ((b.1 r m x y).word (Nat.mod_lt _ (by omega))))
  refine ⟨fun ⟨n, j⟩ e he k => ?_, List.forall_mem_map.2 fun r i j k η e t => ?_⟩ <;> have big := (of_decide_eq_true k).1 <;>
    obtain ⟨rfl, x, y, m⟩ | ⟨j, x, rfl, y⟩ := has_cases k <;> simp only [gating, y]
  · simpa using (own m y big he).1
  · exact (sw' y).1
  · simp only [rowOf_mem ok i] at *
    obtain ⟨p, q⟩ := t.same _ (List.mem_map_of_mem i); simp only [volume_append, volume_cons] at q
    have pos : 0 < volume r.post := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (q.symm ▸ Nat.add_one_pos _))
    have := (own i y big t.ok).2
    rw [p, index_append, index, volume_cons, mul_comm r.lead.size, mul_assoc, ← add_assoc, ← mul_add, Nat.mul_add_div pos, Nat.div_eq_of_lt (index_lt t.range pos),
      add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (t.range _ (by omega))] at this
    exact this.trans (by simp [p, index_append, index, mul_comm r.lead.size, mul_assoc, ← add_assoc, ← mul_add])
  · exact (((b.2 x (List.mem_of_getElem? y)).switch _).2 _).trans (sw' y).2
variable (ok : rowsOk rows) (b : Bounding rows sw) (h : ∀ θ W, N θ W → Reading' rows sw W)
@[reducible] def scene : Scene := ⟨gating rows sw, N, gating_valid ok b, fun θ W n => gating_right ok b (h θ W n)⟩
theorem numbered {j s} (e : sw[j]? = some s) : Numbered (scene ok b h) s.1 (j + 1) := fun θ W o _ _ => by
  simpa [gating, e] using ((h θ W o).2.2 s (List.mem_of_getElem? e)).first.symm
end
/-- The variables of these names. -/
def _root_.Readable.Direct.Once.Gating.part (Γ : Gating) (ns : List ℕ) : Dict := ns.filterMap fun n => Γ.D.find? (·.1.name = n)
theorem part_sub {ns} : c.part ns ⊆ c.D := fun _ m => let ⟨_, _, h⟩ := List.mem_filterMap.1 m; List.mem_of_find?_eq_some h
def namesIn : KL.Spec.Ix → List ℕ | .on vs => vs.map (·.name) | _ => []
def groupsIn (Γ : Gating) (ixs : List KL.Spec.Ix) : List Axes := ixs.map fun x => (Γ.part (namesIn x)).axes
/-- The axes A are those of these indices and of further single entries, and g are the groups of axes by index. -/
def spelt (Γ : Gating) (pad : List ℕ) (ixs : List KL.Spec.Ix) (A : Axes) (g : List Axes) (us : List Label) : Bool :=
  let E := Γ.part (pad ++ ixs.flatMap namesIn); let own := E.map (·.1.name, 0)
  (ixs = ixs.map fun x => .on ((Γ.part (namesIn x)).map (·.1))) ∧ g.map many = (groupsIn Γ ixs).map many ∧ (∀ v ∈ g.flatten, 0 < v.size) ∧
    (bare A).Perm E.axes ∧ us.map (·.1, 0) ⊆ own ∧ own ⊆ us
variable {pad : List ℕ} {ixs : List KL.Spec.Ix} {g : List Axes}
theorem spelt_spans (k : spelt c.toGating pad ixs A g us) : ∀ u ∈ us, ∃ q ∈ c.D, q.1.name = u.1 := fun _ m =>
  let ⟨q, i, j⟩ := List.mem_map.1 ((of_decide_eq_true k).2.2.2.2.1 (List.mem_map_of_mem m)); ⟨q, part_sub i, congrArg Prod.fst j⟩
omit [Setting] in
theorem index_many {η} (r : InRange η) (p : ∀ v ∈ A, 0 < v.size) : index (many A) η = index A η ∧ volume (many A) = volume A := by
  induction A with
  | nil => exact ⟨rfl, rfl⟩
  | cons v A ih =>
    have ih := ih fun w m => p w (.tail _ m); have q := p v (.head _); have := r v q
    rw [many, List.filter_cons, ← many]; split
    · simp [index, ih]
    · simp [index, ih, show η v = 0 by simp at *; omega, show v.size = 1 by simp at *; omega]
theorem spelt_vals (k : spelt c.toGating pad ixs A g us) {η e} (m : Match c.D η e) : vals e ixs = g.map (index · η) := by
  obtain ⟨a, b, p, -⟩ := of_decide_eq_true k
  have := congrArg (List.map (index · η)) b
  rw [List.map_map, groupsIn, List.map_map, List.map_map] at this
  rw [← List.map_congr_left fun B i => (index_many m.range fun v j => p v (List.mem_flatten.2 ⟨B, i, j⟩)).1, congrArg (vals e) a]
  refine List.map_map.trans (Eq.trans (List.map_congr_left fun x _ => (m.radix part_sub).1.trans (index_many m.range fun v j => ?_).1.symm) this.symm)
  obtain ⟨q, i, j⟩ := List.mem_flatMap.1 j
  exact Nat.pos_of_ne_zero fun o => Nat.succ_ne_zero _ ((c.valid.dict.size q (part_sub i)).symm.trans (List.prod_eq_zero (List.mem_map.2 ⟨v, j, o⟩)))
theorem spelt_sized (k : spelt c.toGating pad ixs A g us) (z : c.Sizes A us) : Sized A ∧ ∀ v ∈ A, 1 < v.size ∨ v.masks = [] := by
  have q v (i : v ∈ A) m (j : m ∈ v.masks) := z.iff.1 ⟨v, i, rfl, j⟩
  refine ⟨⟨fun v i m j => ?_, fun v i => ?_⟩, fun v i => or_iff_not_imp_right.2 fun x => ?_⟩
  · obtain ⟨u, -, h, e, rfl⟩ := q v i m j; exact (show v.size = _ from congrArg (·.size) e) ▸ c.valid.fits u h
  · obtain ⟨p, x, y⟩ := List.mem_flatMap.1 ((of_decide_eq_true k).2.2.2.1.subset (mem_bare i))
    exact (c.valid.dict.bare _ (List.mem_flatMap.2 ⟨p, part_sub x, y⟩)).1
  · obtain ⟨m, j⟩ := List.exists_mem_of_ne_nil _ x; obtain ⟨⟨_, _⟩, t, h, e, -⟩ := q v i m j; obtain ⟨p, o, rfl⟩ := spelt_spans k _ t
    exact (show v.size = _ from congrArg (·.size) e) ▸ (c.valid.lead p o _ h).2
theorem sees_leaf {a : Tensor.V} (pad ixs us) (k : spelt c.toGating pad ixs A g us) (z : c.Sizes A us) (G : a.Fair) (ax : a.axes = bare A)
    (be : ∀ v m, a.Bears v m → Bounds' A v m) (val : ∀ θ W, c.N θ W → ∀ η, InRange η → a.val θ η = ind (Alive A η) * W n (g.map (index · η))) :
    Sees c a us us fun W => (KL.Spec.Ex.leaf n ixs).val W := let ⟨_, _, _, p, l⟩ := of_decide_eq_true k
  .living _ us part_sub G (ax ▸ p) be z l fun θ W o η e m => (val θ W o η m.range).trans (by rw [← spelt_vals k m]; rfl)
/-- The groups by which a reading counts the entries of A. -/
def _root_.Readable.Menu.Reading.counts (A : Axes) (g : List Axes) : Reading → Bool
  | .flat _ shape swap => shape = g.map volume ∧ many A = many (swapped swap g).flatten ∧ ∀ v ∈ A ++ g.flatten, 0 < v.size
  | .dealt _ a b => g = [swapped true A] ∧ sizes A = [b, a] ∧ 0 < a * b
  | _ => false
def _root_.Readable.Menu.Reading.file : Reading → String | .flat name .. | .dealt name .. | .cycle name .. | .last name => name | .single _ => ""
section
omit [Setting]
variable {α β : Type} (s : Bool) (l : List α)
theorem swapped_perm : (swapped s l).Perm l := by unfold swapped; split; exacts [.swap .., .rfl]
variable {s l}
theorem swapped_map {f : α → β} : swapped s (l.map f) = (swapped s l).map f := by cases s <;> rcases l with _ | ⟨_, _ | _⟩ <;> rfl
theorem swapped_zip {m : List β} (e : l.length = m.length) : (swapped s l).zip (swapped s m) = swapped s (l.zip m) := by
  cases s <;> rcases l with _ | ⟨_, _ | _⟩ <;> rcases m with _ | ⟨_, _ | _⟩ <;> first | rfl | cases e
theorem swapped_box {l m} (h : InBox l m) : InBox (swapped s l) (swapped s m) := by
  cases s; · exact h
  obtain _ | ⟨a, _ | ⟨b, h⟩⟩ := h; exacts [.nil, .cons a .nil, .cons b (.cons a h)]
end
theorem digits_index {η} (r : InRange η) (p : ∀ v ∈ g.flatten, 0 < v.size) : InBox (g.map (index · η)) (g.map volume) ∧
    digits.V ((g.map (index · η)).zip (g.map volume)) = index g.flatten η := by
  have v (l : List Axes) : (l.map volume).prod = volume l.flatten := by induction l <;> simp [*]
  induction g with
  | nil => exact ⟨.nil, rfl⟩
  | cons B g ih =>
    obtain ⟨p, q⟩ := List.forall_mem_append.1 p; have ih := ih q
    exact ⟨.cons (index_lt r (List.prod_pos (List.forall_mem_map.2 p))) ih.1, (digitsV_cons _ _ ih.1).trans (by rw [ih.2, List.flatten_cons, index_append, v])⟩
theorem Reads.at {r : Reading} (h : Reads W n r) (k : r.counts A g) {η} (i : InRange η) : wordOf r.file (index A η) = W n (g.map (index · η)) := by
  cases r <;> try cases k
  · rename_i swap; obtain ⟨rfl, e, p⟩ := of_decide_eq_true k; obtain ⟨p, q⟩ := List.forall_mem_append.1 p
    have q' := fun v m => q v ((swapped_perm swap g).flatten.subset m)
    rw [h _ (digits_index i q).1, ← swapped_zip (by simp), swapped_map, swapped_map, (digits_index i q').2, ← (index_many i q').1, ← e, (index_many i p).1]; rfl
  · rename_i a b; obtain ⟨rfl, e, p⟩ := of_decide_eq_true k
    obtain _ | ⟨x, _ | ⟨y, _ | _⟩⟩ := A <;> cases e
    have u := i x (Nat.pos_of_mul_pos_left p); have v := i y (Nat.pos_of_mul_pos_right p)
    simp only [swapped, List.map, index, volume_cons, volume_nil, mul_one, one_mul, add_zero]
    rw [h _ (by nlinarith), Nat.mul_add_mod, Nat.mod_eq_of_lt u, Nat.mul_add_div (by omega), Nat.div_eq_of_lt u]; rfl
theorem makes_told (s : Sized A) (le : bitsOf (backwards name) ≤ 48) :
    Makes (fitted.V name A) fun a => ∃ y : Atom.V, a = y ∧ ShowsOn y A fun η => wordOf name (index (bare A) η) := by
  rw [fitted.V, wordsOf.V, if_pos le]; exact (showsOn_told s).bind fun y h => .pure ⟨y, rfl, h.2⟩
/-- Words on axes. -/
theorem makes_fitted {r : Reading} (pad ixs us) (h : ∀ θ W, c.N θ W → Reads W n r) (le : bitsOf (backwards r.file) ≤ 48)
    (k : (spelt c.toGating pad ixs A (groupsIn c.toGating ixs) us ∧ r.counts (bare A) (groupsIn c.toGating ixs) : Bool)) (z : c.Sizes A us) :
    Makes (fitted.V r.file A) fun a => a.axes = bare A ∧ Sees c a us us fun W => (KL.Spec.Ex.leaf n ixs).val W := let ⟨s, t⟩ := of_decide_eq_true k
  (makes_told (spelt_sized s z).1 le).mono fun _ ⟨y, e, Y⟩ => e ▸ ⟨Y.1.1.1.1, sees_leaf pad ixs us s z (Y.2 0).1 Y.1.1.1.1 (fun _ _ => Y.1.1.bears.1)
    fun θ W o η i => (h θ W o).at t i ▸ (Y.2 θ).2 η i⟩
/-- A single number, in one word or two. -/
def partsOf (name : String) : List String := if bitsOf (backwards name) ≤ 48 then [name] else [name ++ "/low", name ++ "/high"]
def numberOf (name : String) : 𝔽 := (partsOf name).foldr (wordOf · 0 + 2 ^ 48 * ·) 0
theorem makes_number : Makes (fitted.V name []) (Lone · (numberOf name)) := by
  have one name : Makes (told.V name []) (Shows · [] fun _ => wordOf name 0) := (showsOn_told (A := []) ⟨nofun, nofun⟩).mono fun _ h => h.2.shows nofun
  have pow (n : ℕ) : ((2 : Tensor.V) ^ n).axes = [] := by
    induction n; · rfl
    exact List.eq_nil_iff_forall_not_mem.2 fun v m => ((pow_succ_eq ▸ mem_mul).1 m).elim (by simp [*]) nofun
  unfold fitted.V wordsOf.V numberOf partsOf; split
  · exact (one _).bind fun y h => .pure ⟨h.1, fun θ => (h.2 θ).congr (by simp)⟩
  exact (one _).bind fun y h => (one _).bind fun x k => .pure ⟨List.eq_nil_iff_forall_not_mem.2 fun v m => by
    simp only [mem_add, mem_mul, h.1, k.1, List.not_mem_nil, pow 48, or_false] at m,
    fun θ => ((h.2 θ).add (Has.ofNat.pow.mul (k.2 θ))).congr (by simp)⟩
theorem Reads.one (h : Reads W n (.flat name [1])) (le : bitsOf (backwards name) ≤ 48) (e) : numberOf name = (KL.Spec.Ex.leaf n [.num 0]).val W e := by
  simp [numberOf, partsOf, le, ← h.first]
theorem Reads.eight {i} (h : Reads W ⟨.weight, i, key⟩ (.single (partsOf name))) (e) : numberOf name = (KL.Ints.wordOf i key).val W e := by
  have (j) (m : j ∈ range 8) := h j (mem_range.1 m)
  simp +contextual [KL.Ints.wordOf, KL.Ints.weight, -mem_range, this, numberOf, show 0 ∈ range 8 by simp]
omit [Setting] in
theorem vals_box {e} (he : Ok e) : InBox (vals e ixs) (ixs.map (·.top + 1)) := by
  have := vals_le he (ixs := ixs) (List.forall₂_refl _)
  simp only [InBox, List.forall₂_map_right_iff] at *; exact this.imp fun _ _ => Nat.lt_succ_of_le
/-- Ranges of words are those of the rules. -/
theorem Reads.within {shape swap} (h : Reads W n (.flat name shape swap)) (k : Keeps name shape.prod) (s : Small W) {least most} (e : wordRange name = (least, most))
    (t : (-2 ^ 126 ≤ least ∧ most ≤ 2 ^ 126) ∧ shape = ixs.map (·.top + 1)) : Rules.Hold { within := [(n, ixs, least, most)] } W := fun x he =>
  have b := t.2 ▸ vals_box he
  ⟨nofun, nofun, List.forall_mem_singleton.2 ((among_small (s ..) t.1.1 t.1.2).1 (by
    rw [h _ b, ← swapped_zip b.length_eq]; simpa only [e] using k _ ((swapped_perm swap shape).prod_eq ▸ digitsV_lt (swapped_box b))))⟩
theorem Reads.within' {a b} (h : Reads W n (.dealt name a b)) (k : Keeps name (a * b)) (s : Small W) {least most} (e : wordRange name = (least, most))
    (t : (-2 ^ 126 ≤ least ∧ most ≤ 2 ^ 126) ∧ [a * b] = ixs.map (·.top + 1)) : Rules.Hold { within := [(n, ixs, least, most)] } W := fun x he =>
  ⟨nofun, nofun, List.forall_mem_singleton.2 ((among_small (s ..) t.1.1 t.1.2).1 (by
    have q := t.2 ▸ vals_box he; dsimp only; generalize vals x ixs = l at *
    obtain _ | ⟨q, ⟨⟩⟩ := q; rename_i i
    have := Nat.mod_lt i (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt q)); have := Nat.div_lt_of_lt_mul (mul_comm a b ▸ q)
    rw [h _ q]; simpa only [e] using k _ (by nlinarith)))⟩

variable [M : Outline] [T : Stating]
/-- w is the tensor n of the rules. -/
structure Weighs (N : Knows) (w : Atom.V) (name : String) (bits : ℕ) (A : Axes) (n : Nm) (g : List Axes) : Prop where
  (bordered : Bordered w A) (fair : (w : Tensor.V).Fair) (name : w.name = name) (bits : w.bits = bits) (other : T.advice ∉ w.reads)
  val : ∀ θ W, N θ W → Small W ∧ ∀ η, InRange η → let x := W n (g.map (index · η))
    ((w : Tensor.V).val θ η = x ∧ (¬Alive A η → x = 0)) ∧ (setsOf w.name w.bits (w.name ∈ T.doubled) ≠ [] → Among (weightRange w.name w.bits).1 (weightRange w.name w.bits).2 x)
variable {w : Atom.V} {bits : ℕ}
theorem Weighs.weak {N'} (h : Weighs N w name bits A n g) (k : ∀ θ W, N' θ W → N θ W) : Weighs N' w name bits A n g := { h with val θ W o := h.val θ W (k θ W o) }
section
variable (h : Weighs c.N w name bits A n g) (pad ixs us) (k : spelt c.toGating pad ixs A g us) (z : c.Sizes A us)
include h k z
theorem Weighs.sees : Sees c w us us fun W => (KL.Spec.Ex.leaf n ixs).val W :=
  sees_leaf pad ixs us k z h.fair h.bordered.1.1 (fun _ _ => h.bordered.bears.1) fun θ W o η i => have q := ((h.val θ W o).2 η i).1
    q.1.trans (ind_mul fun d => by simp [q.2 d]).symm
theorem Weighs.dead {θ e} (o : c.N θ W) (he : Ok e) (d : ¬c.Open W us e) : (KL.Spec.Ex.leaf n ixs).val W e = 0 := let ⟨η, m⟩ := c.valid.dict.place he
  (congrArg (W n) (spelt_vals k m)).trans (((h.val θ W o).2 η m.range).1.2 (mt (Sees.alive z (spelt_spans k) o m).1 d))
theorem Weighs.inRange {least most} (e : weightRange name bits = (least, most)) (t : (-2 ^ 126 ≤ least ∧ least ≤ 0) ∧ 0 ≤ most ∧ most ≤ 2 ^ 126) :
    Says c.N (inRange.V w) (Rules.Hold { within := [(n, ixs, least, most)] }) := by
  have s := h.bordered.2.1; rw [← h.name, ← h.bits] at e
  refine (Adds.inRange (φ := fun W η => W n (g.map (index · η))) (s.symm ▸ h.bordered) h.fair (s.symm ▸ (spelt_sized k z).2) h.other e ⟨t.1.2, t.2.1⟩
    fun θ W o η i => ((h.val θ W o).2 η i).imp (.imp_right fun q d => by simp [q (s ▸ d)]) (by simp only [e]; exact id)).congr fun θ W o =>
    c.valid.dict.forall_iff fun η e m => ?_
  rw [among_small ((h.val θ W o).1 ..) t.1.1 t.2.2, ← spelt_vals k m]
  exact ⟨fun q => ⟨nofun, nofun, List.forall_mem_singleton.2 q⟩, fun q => q.within _ (.head _)⟩
end
/-- Words of a scope: single ones, arrays, and copies. -/
def copied (key : String) : Bool := key ∈ ["q", "k", "silu", "routed_silu"] ∨ key.endsWith "_weights" ∨ key.endsWith "_least"
section
variable {m : Scope.V} {β} {k : Tensor.V → GV β} {R : β → Prop} {C : KL.Spec.World → Prop}
theorem Adds.single {i key'} (h : ∀ θ W, c.N θ W → Reads W ⟨.weight, i, key'⟩ (.single (partsOf s!"{m.place}/{m.family}/{key}"))) (e : m.axesOf key = []) (t : copied key = false)
    (g : ∀ a, (Sees c a [] [] fun W => (KL.Ints.wordOf i key').val W) → Adds c.N (k a) R C) : Adds c.N (Scope.word.V m key >>= k) R C := by
  rw [Scope.word.V, e]
  exact .assoc (.made makes_number fun a l => by rw [if_neg (of_decide_eq_false t)]; exact g a (l.sees fun θ W o e _ => (h θ W o).eight e))
variable {r : Reading} (pad ixs us) (h : ∀ θ W, c.N θ W → Reads W n r) (e : r.file = s!"{m.place}/{m.family}/{key}") (le : bitsOf (backwards r.file) ≤ 48)
  (s : (spelt c.toGating pad ixs (m.axesOf key) (groupsIn c.toGating ixs) us ∧ r.counts (bare (m.axesOf key)) (groupsIn c.toGating ixs) : Bool)) (z : c.Sizes (m.axesOf key) us)
include h e le s z
theorem Adds.array (t : copied key = false) (g : ∀ a, a.axes = bare (m.axesOf key) → (Sees c a us us fun W => (KL.Spec.Ex.leaf n ixs).val W) → Adds c.N (k a) R C) :
    Adds c.N (Scope.word.V m key >>= k) R C := by
  rw [Scope.word.V, ← e]
  exact .assoc (.made (makes_fitted pad ixs us h le s z) fun a l => by rw [if_neg (of_decide_eq_false t)]; exact g a l.1 l.2)
theorem Adds.copied (t : (copied key ∧ ∀ u ∈ us, u.2 = 0 : Bool)) (d : us.Nodup) (keeps : ∀ θ W, c.N θ W → Keeps r.file (volume (m.axesOf key)))
    (g : ∀ a (E : Tabs 𝔽 → Prop), (Sees (c.and fun θ _ => E θ) a us us fun W => (KL.Spec.Ex.leaf n ixs).val W) → Adds (c.and fun θ _ => E θ).N (k a) R C) :
    Adds c.N (Scope.word.V m key >>= k) R C := by
  obtain ⟨s, q⟩ := of_decide_eq_true s; obtain ⟨t, o⟩ := of_decide_eq_true t; obtain ⟨a, b⟩ := spelt_sized s z
  rw [Scope.word.V, ← e]
  refine .assoc (.made (makes_told a le) ?_); rintro _ ⟨y, rfl, Y⟩
  rw [if_pos (of_decide_eq_true t)]
  refine .copy Y (fun v i => or_iff_not_imp_right.2 fun x => ⟨(b v i).resolve_right x, ?_⟩) keeps fun x X F => g x _ (sees_leaf pad ixs us s z F X.1.1
    (fun _ _ => X.bears.1) fun θ W n η i => by rw [n.2 η i, X.2.1, X.1.1, (h θ W n.1).at q i])
  have n : ((us.filter c.has).map fun u => c.lead u.1).Nodup := (d.filter _).map_on fun u i u' i' y => by
    obtain ⟨i, j⟩ := List.mem_filter.1 i; obtain ⟨i', j'⟩ := List.mem_filter.1 i'
    obtain ⟨p, f, l⟩ := spelt_spans s u i; obtain ⟨p', f', l'⟩ := spelt_spans s u' i'
    have := c.valid.dict.apart f f' (c.valid.lead p f u.2 (l ▸ j)).1 (l ▸ y ▸ l' ▸ (c.valid.lead p' f' u'.2 (l' ▸ j')).1)
    exact Prod.ext (l ▸ l' ▸ this ▸ rfl) ((o u i).trans (o u' i').symm)
  have := congrArg (List.map Prod.fst) z
  rw [List.map_map, List.map_flatMap] at this
  have := (List.nodup_flatMap.1 (this ▸ n :)).1 v i
  revert this x; rcases v.masks with _ | ⟨_, _ | _⟩ <;> simp
end
theorem Adds.forget {α} {m : GV α} {Q C E} (h : Adds c.N m Q C) : Adds (c.and E).N m Q C := h.weak (fun _ _ => And.left) fun _ _ _ => .rfl

/-! ## What is known -/
variable [Depth]
omit M T
def allReadings : List Reading := (modelReadings ++ (List.range KL.Menu.layers).flatMap fun i => layerReadings s!"layer{i}").map (·.2)
def _root_.Readable.Menu.Reading.Listed : Reading → Prop
  | .flat name shape _ => InFile name shape.prod | .dealt name a b => InFile name (a * b) | _ => True
/-- All words, masks and switches are filed. -/
structure Filing : Prop where
  model : ∀ q ∈ modelMasks, Bound q.2.1 q.2.2.1
  layer : ∀ i < KL.Menu.layers, ∀ q ∈ layerMasks, Bound (s!"layer{i}" ++ ("/" ++ q.1)) q.2
  owner : ∀ family ∈ ["ints", "super", "wide"], Switch "start" family "family"
  switch : ∀ i < KL.Menu.layers, ∀ q ∈ kinds, ∀ k ∈ q.2, Switch s!"layer{i}" q.1 k
  listed : ∀ r ∈ allReadings, r.Listed
def _root_.Readable.Menu.Reading.Kept : Reading → Prop
  | .flat name shape _ => name.toList.take 5 ≠ "mask/".toList → Keeps name shape.prod | .dealt name a b => Keeps name (a * b) | _ => True
/-- **The weights have the words, and these keep their ranges.** -/
structure Told (w : Tensors) : Prop where
  (words : HasWording wordOf w) (kept : ∀ r ∈ allReadings, r.Kept)
variable {w : Tensors} {i : ℕ} {r : Reading}
theorem Told.model (h : Told W.weights) (m : (key, r) ∈ modelReadings) : Reads W ⟨.weight, 0, key⟩ r ∧ r.Kept :=
  ⟨h.words.model _ m, h.kept _ (List.mem_map.2 ⟨_, List.mem_append_left _ m, rfl⟩)⟩
theorem Told.layer (h : Told W.weights) (lt : i < KL.Menu.layers) (m : (key, r) ∈ layerReadings s!"layer{i}") : Reads W ⟨.weight, i + 1, key⟩ r ∧ r.Kept :=
  ⟨h.words.layer i lt _ m, h.kept _ (List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, m⟩), rfl⟩)⟩
end Readable.Menu.Said
