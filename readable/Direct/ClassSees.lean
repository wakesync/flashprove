-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tensors under masks, read on the variables of the rules. -/
import Direct.TensorAlgebra
import Direct.FormatRooms
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Once
open KL KL.Spec Finset Function
variable [Setting]
/-- The name of a variable, and 0 for its own mask or the number of a switch. -/
abbrev Label := ℕ × ℕ
abbrev Knows := Tabs F → Spec.World → Prop
/-- Variables with their axes, and the masks on these with their numbers in the rules. -/
structure Gating where
  (D : Dict) (has : Label → Bool) (lead : ℕ → Axis) (mask : Label → Mask) (ex : Label → Spec.Ex)
namespace Gating
variable (Γ : Gating) (W : Spec.World)
def Open (us : List Label) (e : Env) : Prop := ∀ u ∈ us, Γ.has u → (Γ.ex u).val W e = 1
def gate (us : List Label) (e : Env) : ℤ := (us.map fun u => (Γ.ex u).val W e).prod
structure Valid : Prop where
  (dict : Γ.D.Valid) (names : (Γ.D.map (·.1.name)).Nodup)
  lead : ∀ q ∈ Γ.D, ∀ j, Γ.has (q.1.name, j) → Γ.lead q.1.name ∈ q.2 ∧ 1 < (Γ.lead q.1.name).size
  ex : ∀ u, ∀ v ∈ (Γ.ex u).free, v.name = u.1
  alike : ∀ u z : Label, 0 < u.2 → u.2 = z.2 → Γ.ex u = Γ.ex z
  fits : ∀ u, Γ.has u → (Γ.mask u).Fits (Γ.lead u.1).size
structure Right : Prop where
  bit : ∀ u e, Ok e → Γ.has u → (Γ.ex u).val W e = 0 ∨ (Γ.ex u).val W e = 1
  same : ∀ q ∈ Γ.D, ∀ j, Γ.has (q.1.name, j) → ∀ η e, Match Γ.D η e →
    ((Γ.mask (q.1.name, j)).On (η (Γ.lead q.1.name)) ↔ (Γ.ex (q.1.name, j)).val W e = 1)
/-- The masks on these variables, each once, and the labels of the others. -/
def among (E : Dict) (us : List Label) : List Label := (us.filter fun u => Γ.has u ∧ u.1 ∈ E.map (·.1.name)).dedup
end Gating
def offOf (E : Dict) (us : List Label) : List Label := us.filter (·.1 ∉ E.map (·.1.name))
/-- With what is known of tensors and weights. -/
structure Scene extends Gating where
  N : Knows
  (valid : toGating.Valid) (right : ∀ θ W, N θ W → toGating.Right W)
def Scene.and (c : Scene) (E : Knows) : Scene := { c with N θ W := c.N θ W ∧ E θ W, right θ W h := c.right θ W h.1 }
/-- a has the variables and at most the masks us. It is f where these are 1, and 0 where one of zs isn't. -/
structure Sees (c : Scene) (a : Tensor.V) (us zs : List Label) (f : Spec.World → Env → ℤ) : Prop where
  fair : a.Fair
  axes : ∀ v, v ∈ a.axes ↔ ∃ q ∈ c.D, (q.1.name, 0) ∈ us ∧ v ∈ q.2
  spans : ∀ u ∈ us, (u.1, 0) ∈ us ∧ ∃ q ∈ c.D, q.1.name = u.1
  bears : ∀ v m, a.Bears v m → ∃ u ∈ us, c.has u ∧ v = c.lead u.1 ∧ m = c.mask u
  val : ∀ θ W, c.N θ W → ∀ η e, Match c.D η e → (c.Open W us e → a.val θ η = f W e) ∧ (¬c.Open W zs e → a.val θ η = 0)
variable {c : Scene} {a b : Tensor.V} {us zs us' zs' gs : List Label} {f g : Spec.World → Env → ℤ} {θ : Tabs F} {W : Spec.World} {η ξ : Place} {e : Env}
  {D E : Dict} {v : Var} {A B : Axes}
omit [Setting] in
theorem _root_.Readable.Direct.Dict.Valid.apart (V : D.Valid) {p q} (m : p ∈ D) (n : q ∈ D) {x} (a : x ∈ p.2) (b : x ∈ q.2) : p = q := by
  by_contra ne
  have : Std.Symm (List.Disjoint on fun x : Var × Axes => x.2) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact ((List.nodup_flatMap.1 V.nodup).2.forall m n ne) a b
omit [Setting] in
theorem _root_.Readable.Direct.Match.update (h : Match D η e) (V : D.Valid) (m : (v, A) ∈ D) (r : InRange ξ) (u : ∀ a ∉ A, ξ a = η a) :
    Match D ξ (update e v (index A ξ)) := by
  have s := V.size _ m; have lt := index_lt (A := A) r (by simp_all)
  refine ⟨r, h.ok.update (by simp at s; omega), fun q k => ⟨?_, (h.same q k).2⟩⟩
  by_cases z : q = (v, A); · subst z; simp
  rw [update_of_ne fun y => z (List.inj_on_of_nodup_map V.vars k m y), (h.same q k).1]
  exact index_congr fun x y => (u x fun w => z (V.apart k m y w)).symm
omit [Setting] in
theorem _root_.Readable.Direct.Match.over {φ : Place → F} {g : Env → ℤ} (V : D.Valid) (s : E ⊆ D) (m : Match D η e)
    (h : ∀ ξ e', Match D ξ e' → (∀ v ∉ E.map (·.1), e' v = e v) → φ ξ = g e') : sumOn E.axes φ η = (summed (E.map (·.1)) g e : ℤ) := by
  induction E generalizing η e with
  | nil => exact h η e m fun _ _ => rfl
  | cons q E ih =>
    have k := s (.head _)
    simp only [Dict.axes, List.flatMap_cons, List.map_cons, summed, sumOn_append, Int.cast_sum, ← V.size q k]
    exact sumOn_index ((List.nodup_flatMap.1 V.nodup).1 q k) m.range fun ξ r u => ih (fun _ y => s (.tail _ y)) (m.update V k r u) fun ζ e' x y =>
      h ζ e' x fun v n => (y v fun z => n (.tail _ z)).trans (update_of_ne (by rintro rfl; exact n (.head _)) ..)
theorem Gating.open_append {Γ : Gating} : Γ.Open W (us ++ us') e ↔ Γ.Open W us e ∧ Γ.Open W us' e := List.forall_mem_append
theorem Gating.Valid.off {Γ : Gating} (V : Γ.Valid) {e'} (h : ∀ v ∉ E.map (·.1), e' v = e v) : Γ.Open W (offOf E us) e' ↔ Γ.Open W (offOf E us) e :=
  forall₃_congr fun u m _ => by
    rw [Ex.val_free _ fun v k => h v fun y => ?_]
    obtain ⟨q, z, rfl⟩ := List.mem_map.1 y
    exact of_decide_eq_true (List.mem_filter.1 m).2 (List.mem_map.2 ⟨q, z, V.ex u _ k⟩)
theorem Gating.Right.gate {Γ : Gating} (h : Γ.Right W) (he : Ok e) (k : ∀ u ∈ us, Γ.has u) : (Γ.gate W us e : F) = ind (Γ.Open W us e) := by
  rw [Gating.gate, Gating.Open, ← prod_ind, Int.cast_list_prod, List.map_map]
  exact congrArg _ (List.map_congr_left fun u m => by rcases h.bit u e he (k u m) with z | z <;> simp [z, k u m])
namespace Sees
theorem lit (h : Sees c a us zs f) (n : c.N θ W) (m : Match c.D η e) (o : c.Open W us e) : a.Lit η := fun v x k => by
  obtain ⟨⟨_, j⟩, y, z, rfl, rfl⟩ := h.bears v x k; obtain ⟨-, q, p, rfl⟩ := h.spans _ y
  exact ((c.right θ W n).same q p j z η e m).2 (o _ y z)
theorem here (h : Sees c a us zs f) (n : c.N θ W) (m : Match c.D η e) (o : c.Open W us e) : HasOn (· = η) a θ fun _ => f W e :=
  ⟨h.fair, by rintro _ - rfl; exact ⟨h.lit n m o, (h.val θ W n _ e m).1 o⟩⟩
theorem left {E} (h : Sees c a us zs f) : Sees (c.and E) a us zs f := { h with val θ W n := h.val θ W n.1 }
theorem congr (h : Sees c a us zs f) (k : ∀ θ W, c.N θ W → ∀ e, Ok e → c.Open W us e → (f W e : F) = g W e) : Sees c a us zs g :=
  { h with val θ W n η e m := (h.val θ W n η e m).imp_left fun x o => (x o).trans (k θ W n e m.ok o) }
/-- Other lists with the same meaning. -/
theorem tidy (h : Sees c a us zs f) (x : us.dedup = us') (y : zs.dedup = zs') : Sees c a us' zs' f := by
  subst x y; exact ⟨h.1, by simpa using h.2, by simpa using h.3, by simpa using h.4, by simpa [Gating.Open] using h.5⟩
theorem join {x} (h : Sees c a us zs f) (h' : Sees c b us' zs' g) (G : x.Fair) (ax : ∀ v, v ∈ x.axes ↔ v ∈ a.axes ∨ v ∈ b.axes)
    (be : ∀ v m, x.Bears v m → a.Bears v m ∨ b.Bears v m) {ys k} (val : ∀ θ W, c.N θ W → ∀ η e, Match c.D η e →
      (c.Open W us e → c.Open W us' e → x.val θ η = k W e) ∧ (¬c.Open W ys e → x.val θ η = 0)) : Sees c x (us ++ us') ys k :=
  ⟨G, fun v => by simp only [ax, h.axes, h'.axes, List.mem_append, or_and_right, and_or_left, exists_or],
    List.forall_mem_append.2 ⟨fun u m => (h.spans u m).imp_left (List.mem_append_left _), fun u m => (h'.spans u m).imp_left (List.mem_append_right _)⟩,
    fun v m k => (be v m k).elim (fun k => (h.bears v m k).imp fun _ => .imp_left (List.mem_append_left _))
      fun k => (h'.bears v m k).imp fun _ => .imp_left (List.mem_append_right _),
    fun θ W n η e m => (val θ W n η e m).imp_left fun x o => x (Gating.open_append.1 o).1 (Gating.open_append.1 o).2⟩
theorem add (h : Sees c a us zs f) (h' : Sees c b us' zs' g) : Sees c (a + b) (us ++ us') (zs.filter (· ∈ zs')) fun W e => f W e + g W e :=
  h.join h' ((Val.self (θ := 0) h.fair).add (.self h'.fair)).1 (fun _ => mem_add) (fun _ _ => (bears_add h.fair h'.fair).1) fun θ W n η e m =>
    ⟨fun o o' => by simpa using (((h.here n m o).add (h'.here n m o')).2 η m.range rfl).2, fun o => add_zero_of h.fair h'.fair m.range
      ((h.val θ W n η e m).2 fun k => o fun u y => k u (List.mem_filter.1 y).1) ((h'.val θ W n η e m).2 fun k => o fun u y => k u (by simpa using (List.mem_filter.1 y).2))⟩
theorem mul (h : Sees c a us zs f) (h' : Sees c b us' zs' g) : Sees c (a * b) (us ++ us') (zs ++ zs') fun W e => f W e * g W e :=
  h.join h' ((Val.self (θ := 0) h.fair).mul (.self h'.fair)).1 (fun _ => mem_mul) (fun _ _ => bears_mul h.fair h'.fair) fun θ W n η e m =>
    ⟨fun o o' => by simpa using (((h.here n m o).mul (h'.here n m o')).2 η m.range rfl).2, fun o => mul_zero_of h.fair h'.fair m.range
      ((not_and_or.1 (mt Gating.open_append.2 o)).imp (h.val θ W n η e m).2 (h'.val θ W n η e m).2)⟩
/-- A tensor without masks on the variables E. -/
theorem plain (E : Dict) (s : E ⊆ c.D) (G : a.Good) (ax : a.axes.Perm E.axes) (val : ∀ θ W, c.N θ W → ∀ η e, Match c.D η e → a.val θ η = f W e) :
    Sees c a (E.map (·.1.name, 0)) [] f :=
  ⟨G.toFair, fun v => by
      simp only [ax.mem_iff, Dict.axes, List.mem_flatMap, List.mem_map, Prod.mk.injEq, and_true]
      exact ⟨fun ⟨q, m, k⟩ => ⟨q, s m, ⟨q, m, rfl⟩, k⟩, fun ⟨q, m, ⟨p, n, e⟩, k⟩ => ⟨p, n, List.inj_on_of_nodup_map c.valid.names (s n) m e ▸ k⟩⟩,
    List.forall_mem_map.2 fun q m => ⟨List.mem_map_of_mem m, q, s m, rfl⟩, fun v m k => (G.plain v m k).elim,
    fun θ W n η e m => ⟨fun _ => val θ W n η e m, fun o => (o nofun).elim⟩⟩
theorem number {z : ℤ} : Sees c (Tensor.number.V z) [] [] fun _ _ => z :=
  plain [] nofun (Has.number (θ := 0) (by simp)).1 .rfl fun θ _ _ η _ m => by simpa using (Has.number (θ := θ) (c := z) (by simp)).2 η m.range
theorem ofNat {k : ℕ} : Sees c (OfNat.ofNat k) [] [] fun _ _ => k := number (z := k)
theorem natCast {k : ℕ} : Sees c (k : Tensor.V) [] [] fun _ _ => k := number (z := k)
theorem intCast {z : ℤ} : Sees c (z : Tensor.V) [] [] fun _ _ => z := number
theorem neg (h : Sees c a us zs f) : Sees c (-a) us zs fun W e => -f W e := by have := h.mul (number (z := -1)); simp at this; exact this
theorem sub (h : Sees c a us zs f) (h' : Sees c b us' zs' g) : Sees c (a - b) (us ++ us') (zs.filter (· ∈ zs')) fun W e => f W e - g W e := h.add h'.neg
theorem pow (h : Sees c a [] [] f) {k : ℕ} : Sees c (a ^ k) [] [] fun W e => f W e ^ k := by
  induction k with
  | zero => exact (ofNat (k := 1)).congr (by simp)
  | succ k ih => rw [pow_succ_eq]; simpa [pow_succ] using ih.mul h
/-- **A sum over the variables E**, whose masks gs are among zs. -/
theorem sums (E : Dict) (h : Sees c a us zs f) (s : E ⊆ c.D) (n : (Readable.bare A).Nodup) (p : ∀ v, v ∈ Readable.bare A ↔ v ∈ E.axes) (d : E.axes.Nodup)
    (x : c.among E us = gs) (dark : gs ⊆ zs) : Sees c (Tensor.summed.V a A) (offOf E us) (offOf E zs)
      fun W => summed (E.map (·.1)) fun e => c.gate W gs e * f W e := by
  have V := c.valid.dict
  have b : Bare (Readable.bare A) := fun v m => let ⟨q, i, j⟩ := List.mem_flatMap.1 ((p v).1 m); V.bare v (List.mem_flatMap.2 ⟨q, s i, j⟩)
  have off {q} (m : q ∈ c.D) {v} (k : v ∈ q.2) : v ∈ Readable.bare A ↔ q.1.name ∈ E.map (·.1.name) := by
    simp only [p, Dict.axes, List.mem_flatMap, List.mem_map]
    exact exists_congr fun y => and_congr_right fun i => ⟨fun j => by rw [V.apart (s i) m j k], fun j => List.inj_on_of_nodup_map c.valid.names (s i) m j ▸ k⟩
  have mem {u l} : u ∈ offOf E l ↔ u ∈ l ∧ u.1 ∉ E.map (·.1.name) := by simp only [offOf, List.mem_filter, decide_eq_true_eq]
  have mg {u} : u ∈ gs ↔ u ∈ us ∧ c.has u ∧ u.1 ∈ E.map (·.1.name) := by simp only [← x, Gating.among, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  rw [show Tensor.summed.V a A = Tensor.summed.V a (Readable.bare A) by simp only [Tensor.summed.V, bare_bare]]
  have S θ := (Val.self (θ := θ) h.fair).summed n b
  refine ⟨(S 0).1, fun v => ?_, fun u m => (h.spans u (mem.1 m).1).imp_left fun k => mem.2 ⟨k, (mem.1 m).2⟩, fun v m k => ?_, fun θ W k η e m => ?_⟩
  · simp only [mem_summed b, h.axes, mem]
    exact ⟨fun ⟨⟨q, i, j, l⟩, o⟩ => ⟨q, i, ⟨j, mt (off i l).2 o⟩, l⟩, fun ⟨q, i, j, l⟩ => ⟨⟨q, i, j.1, l⟩, mt (off i l).1 j.2⟩⟩
  · obtain ⟨k, o⟩ := (bears_summed b).1 k
    obtain ⟨⟨_, j⟩, y, z, rfl, rfl⟩ := h.bears v m k; obtain ⟨-, q, i, rfl⟩ := h.spans _ y
    exact ⟨_, mem.2 ⟨y, mt (off i (c.valid.lead q i j z).1).2 o⟩, z, rfl, rfl⟩
  rw [(S θ).2 η m.range, sumOn_same n d p]
  refine ⟨fun o => m.over V s fun ξ e' r u => ?_, fun o => (m.over (g := 0) V s fun ξ e' r u => ?_).trans ?_⟩
  · rw [Int.cast_mul, (c.right θ W k).gate r.ok fun u y => (mg.1 y).2.1]
    by_cases l : c.Open W gs e'
    · have all : c.Open W us e' := fun y i j => if z : _ then l y (mg.2 ⟨i, j, z⟩) j else (c.valid.off u).2 o y (mem.2 ⟨i, z⟩) j
      rw [ind_pos l, ind_pos ((((h.lit k r all).alive h.fair).sub (B := among _ _) (List.filter_subset_self _)).many), (h.val θ W k ξ e' r).1 all]
    · rw [ind_neg l, (h.val θ W k ξ e' r).2 fun z => l fun y i => z y (dark i), zero_mul, mul_zero]
  · rw [(h.val θ W k ξ e' r).2 fun z => o ((c.valid.off u).1 fun y i => z y (mem.1 i).1)]; simp
  · generalize E.map (·.1) = l; clear * -; induction l generalizing e <;> simp_all [summed]
theorem across (E : Dict) (h : Sees c a us zs f) (s : E ⊆ c.D) (p : Readable.bare A = E.axes) (d : E.axes.Nodup) (x : c.among E us = gs) (dark : gs ⊆ zs) :
    Sees c (Tensor.summed.V a A) (offOf E us) (offOf E zs) fun W => summed (E.map (·.1)) fun e => c.gate W gs e * f W e :=
  h.sums E s (p ▸ d) (by simp [p]) d x dark
/-- Over all its axes. -/
theorem whole (E : Dict) (h : Sees c a us zs f) (s : E ⊆ c.D) (p : offOf E us = [] ∧ E.map (·.1.name, 0) ⊆ us) (d : E.axes.Nodup) (x : c.among E us = gs) (dark : gs ⊆ zs) :
    Sees c (Tensor.summed.V a a.axes) [] (offOf E zs) fun W => summed (E.map (·.1)) fun e => c.gate W gs e * f W e := by
  have b := h.fair.axes.2.1.unmasked.bare
  refine p.1 ▸ h.sums E s (b.symm ▸ h.fair.axes.1) (fun v => ?_) d x dark
  simp only [b, h.axes, Dict.axes, List.mem_flatMap]
  refine ⟨fun ⟨q, i, j, l⟩ => ?_, fun ⟨q, i, l⟩ => ⟨q, s i, p.2 (List.mem_map_of_mem i), l⟩⟩
  obtain ⟨y, k, z⟩ := List.mem_map.1 (by simpa using List.filter_eq_nil_iff.1 p.1 _ j : q.1.name ∈ E.map (·.1.name))
  exact ⟨y, k, List.inj_on_of_nodup_map c.valid.names (s k) i z ▸ l⟩
/-- New names for variables without masks. -/
theorem rename (σ : Var → Var) (ρ : ℕ → ℕ) (h : Sees c a us zs f) (x : Bare A) (y : Bare B) (s : ∀ p ∈ A.zip B, p.1.size = p.2.size)
    (top : ∀ v, (σ v).top = v.top ∧ (ρ v.name = v.name → σ v = v)) (onto : ∀ q ∈ c.D, (σ q.1, q.2.map (newName A B)) ∈ c.D ∧ (σ q.1).name = ρ q.1.name)
    (keep : ∀ u ∈ us ++ zs, (c.has u → ρ u.1 = u.1 ∧ c.lead u.1 ∉ A) ∧ (c.has (ρ u.1, u.2) → ρ u.1 = u.1)) :
    Sees c (Tensor.rename.V a A B) (us.map fun u => (ρ u.1, u.2)) zs fun W e => f W (e ∘ σ) := by
  have S θ := (Val.self (θ := θ) h.fair).rename x y s
  refine ⟨(S 0).1, fun v => ?_, List.forall_mem_map.2 fun u m => ?_, fun v m k => ?_, fun θ W k η e m => ?_⟩
  · simp only [mem_rename x y, h.axes]
    refine ⟨fun ⟨w, ⟨q, i, j, l⟩, z⟩ => ⟨_, (onto q i).1, List.mem_map.2 ⟨_, j, by rw [(onto q i).2]⟩, z ▸ List.mem_map_of_mem l⟩, fun ⟨q, i, j, l⟩ => ?_⟩
    obtain ⟨u, j, z⟩ := List.mem_map.1 j; obtain ⟨j, p, o, t⟩ := h.spans u j
    rw [← List.inj_on_of_nodup_map c.valid.names (onto p o).1 i ((onto p o).2.trans (t ▸ congrArg Prod.fst z))] at l
    obtain ⟨w, l', rfl⟩ := List.mem_map.1 l; exact ⟨w, ⟨p, o, t ▸ j, l'⟩, rfl⟩
  · obtain ⟨j, p, o, t⟩ := h.spans u m; exact ⟨List.mem_map.2 ⟨_, j, rfl⟩, _, (onto p o).1, t ▸ (onto p o).2⟩
  · obtain ⟨w, rfl, k'⟩ := bears_rename x y k; obtain ⟨u, i, j, rfl, rfl⟩ := h.bears w m k'
    have := (keep u (List.mem_append_left _ i)).1 j
    exact ⟨u, List.mem_map.2 ⟨u, i, by rw [this.1]⟩, j, (newName_cases ..).resolve_right fun z => this.2 (List.of_mem_zip z).1, rfl⟩
  have r : Match c.D (η ∘ newName A B) (e ∘ σ) := ⟨m.range.newName s, fun v => (top v).1 ▸ m.ok _, fun q i => ⟨(m.get (onto q i).1).trans
    (index_map _ fun w _ => (newName_cases A B w).elim (congrArg _) fun z => (s _ z).symm).1, (m.same q i).2⟩⟩
  have same u (i : u ∈ us ++ zs) (j : c.has u) : (c.ex u).val W (e ∘ σ) = (c.ex u).val W e :=
    Ex.val_free _ fun v z => congrArg e ((top v).2 (by rw [c.valid.ex u v z, ((keep u i).1 j).1]))
  rw [(S θ).2 η m.range]
  refine (h.val θ W k _ _ r).imp (fun z o => z fun u i j => ?_) fun z o => z fun l => o fun u i j => same u (List.mem_append_right _ i) j ▸ l u i j
  have i' := List.mem_append_left zs i
  rw [same u i' j]; exact o u (List.mem_map.2 ⟨u, i, by rw [((keep u i').1 j).1]⟩) j
/-- The masks of these axes are those of the labels. -/
def _root_.Readable.Direct.Once.Gating.Sizes (Γ : Gating) (A : Axes) (us : List Label) : Prop :=
  (A.flatMap fun w => w.masks.map ({ w with masks := [] }, ·)) = (us.filter Γ.has).map fun u => (Γ.lead u.1, Γ.mask u)
theorem _root_.Readable.Direct.Once.Gating.Sizes.iff {Γ : Gating} (h : Γ.Sizes A us) {v m} : Bounds' A v m ↔ ∃ u ∈ us, Γ.has u ∧ v = Γ.lead u.1 ∧ m = Γ.mask u := by
  have := congrArg ((v, m) ∈ ·) h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq, eq_iff_iff] at this
  simp only [Bounds']; grind
theorem alive (h : c.Sizes A us) (sp : ∀ u ∈ us, ∃ q ∈ c.D, q.1.name = u.1) (n : c.N θ W) (m : Match c.D η e) : Alive A η ↔ c.Open W us e := by
  simp only [alive_iff, h.iff]
  refine ⟨fun k ⟨_, j⟩ i z => ?_, ?_⟩
  · obtain ⟨q, p, rfl⟩ := sp _ i; exact ((c.right θ W n).same q p j z η e m).1 (k _ _ ⟨_, i, z, rfl, rfl⟩)
  · rintro k _ _ ⟨⟨_, j⟩, i, z, rfl, rfl⟩; obtain ⟨q, p, rfl⟩ := sp _ i; exact ((c.right θ W n).same q p j z η e m).2 (k _ i z)
/-- A tensor that lives on the axes A. -/
theorem living (E : Dict) (us) (s : E ⊆ c.D) (G : a.Fair) (ax : a.axes.Perm E.axes) (be : ∀ v m, a.Bears v m → Bounds' A v m) (h : c.Sizes A us)
    (l : us.map (·.1, 0) ⊆ E.map (·.1.name, 0) ∧ E.map (·.1.name, 0) ⊆ us)
    (val : ∀ θ W, c.N θ W → ∀ η e, Match c.D η e → a.val θ η = ind (Alive A η) * f W e) : Sees c a us us f := by
  have sp u (m : u ∈ us) : (u.1, 0) ∈ us ∧ ∃ q ∈ c.D, q.1.name = u.1 := have k := l.1 (List.mem_map_of_mem m)
    ⟨l.2 k, let ⟨q, i, j⟩ := List.mem_map.1 k; ⟨q, s i, congrArg Prod.fst j⟩⟩
  refine ⟨G, fun v => ?_, sp, fun v m k => h.iff.1 (be v m k), fun θ W n η e m => ?_⟩
  · simp only [ax.mem_iff, Dict.axes, List.mem_flatMap]
    refine ⟨fun ⟨q, m, k⟩ => ⟨q, s m, l.2 (List.mem_map_of_mem m), k⟩, fun ⟨q, m, i, k⟩ => ?_⟩
    obtain ⟨p, j, z⟩ := List.mem_map.1 (l.1 (List.mem_map_of_mem i))
    exact ⟨p, j, List.inj_on_of_nodup_map c.valid.names (s j) m (congrArg Prod.fst z) ▸ k⟩
  rw [val θ W n η e m, alive h (fun u i => (sp u i).2) n m]
  exact ⟨fun o => by rw [ind_pos o, one_mul], fun o => by rw [ind_neg o, zero_mul]⟩
theorem shows {y : Atom.V} {φ} (E : Dict) (us) (h : ShowsOn y A φ) (s : E ⊆ c.D) (ax : (Readable.bare A).Perm E.axes) (z : c.Sizes A us)
    (l : us.map (·.1, 0) ⊆ E.map (·.1.name, 0) ∧ E.map (·.1.name, 0) ⊆ us) (val : ∀ θ W, c.N θ W → ∀ η e, Match c.D η e → φ η = f W e) : Sees c y us us f :=
  living E us s (h.2 0).1 (h.1.1.1.1 ▸ ax) (fun _ _ => h.1.1.bears.1) z l fun θ W n η e m => val θ W n η e m ▸ (h.2 θ).2 η m.range
theorem shown {y : Atom.V} {φ} (E : Dict) (h : Shows y A φ) (s : E ⊆ c.D) (ax : A.Perm E.axes)
    (val : ∀ θ W, c.N θ W → ∀ η e, Match c.D η e → φ η = f W e) : Sees c y (E.map (·.1.name, 0)) [] f :=
  plain E s (h.2 0).1 (h.1 ▸ ax) fun θ W n η e m => val θ W n η e m ▸ (h.2 θ).2 η m.range
/-- The entry k of a variable. The masks of A are those of ks. -/
theorem fix (v : Var) (ks) {k} (h : Sees c a us zs f) (s : (v, Readable.bare A) ∈ c.D) (u : Fitted A) (z : c.Sizes A ks ∨ Unmasked A ∧ ks = [(v.name, 0)])
    (l : ks.map (·.1, 0) ⊆ [(v.name, 0)] ∧ [(v.name, 0)] ⊆ ks) (le : k ≤ v.top) (x : c.among [(v, [])] (ks ++ us) = gs) (dark : gs ⊆ zs) :
    Sees c (Tensor.fix.V a A k) (offOf [(v, [])] us) (offOf [(v, [])] zs) fun W e => c.gate W gs (update e v k) * f W (update e v k) := by
  have V := c.valid.dict; have n := (List.nodup_flatMap.1 V.nodup).1 _ s; have s' : [(v, Readable.bare A)] ⊆ c.D := by simpa using s
  have p : Proper (Readable.bare A) := ⟨n, fun w m => V.bare w (List.mem_flatMap.2 ⟨_, s, m⟩), fun w m => Nat.pos_of_ne_zero fun o =>
    (V.size _ s).symm.trans (List.prod_eq_zero (List.mem_map.2 ⟨w, m, o⟩)) |> Nat.succ_ne_zero _⟩
  have Y θ := val_entryAt (θ := θ) (n := k) p u
  have be w m (b : (entryAt A k : Tensor.V).Bears w m) : Bounds' A w m := masked_bare (A := A) ▸ ((bears_single p).1 b).2
  have y : Sees c (entryAt A k) ks [] fun _ e => if e v = k then 1 else 0 := by
    obtain z | ⟨z, rfl⟩ := z
    · exact { living [(v, Readable.bare A)] ks s' (Y 0).1 (.of_eq (List.append_nil _).symm) be z l (f := fun _ e => if e v = k then 1 else 0) fun θ W _ η e m => by
        rw [(Y θ).2 η m.range, m.get s]; simp with val := fun θ W o η e m => ⟨fun t => by
          rw [(Y θ).2 η m.range, m.get s]; dsimp only; rw [ind_pos ((alive z (fun u i => ⟨_, s, (congrArg Prod.fst (List.mem_singleton.1 (l.1 (List.mem_map_of_mem i)))).symm⟩) o m).2 t)]
          simp, fun o => (o nofun).elim⟩ }
    · exact plain [(v, Readable.bare A)] s' ⟨(Y 0).1, fun w m b => z.bounds (be w m b)⟩ (.of_eq (List.append_nil _).symm) fun θ W _ η e m => by
        rw [(Y θ).2 η m.range, m.get s]; dsimp only; rw [ind_pos z.alive]; simp
  have := (y.mul h).across [(v, Readable.bare A)] (A := Readable.bare A) s' (by simp [Dict.axes]) (by simpa [Dict.axes]) x dark
  rw [show offOf _ (ks ++ us) = offOf [(v, [])] us from (List.filter_append ..).trans (by
    rw [List.filter_eq_nil_iff.2 fun u i => by simpa using congrArg Prod.fst (List.mem_singleton.1 (l.1 (List.mem_map_of_mem i)))]; rfl)] at this
  exact fix_eq ▸ this.congr fun _ _ _ _ _ _ => by simp [summed, Nat.lt_succ_of_le le]
end Sees
open Lean Elab Tactic Meta in
/-- Closes l = ?x for a list of labels with its value. -/
elab "labels" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  let rec go (fuel : ℕ) (l : Expr) : MetaM (List (ℕ × ℕ)) := do
    let fuel + 1 := fuel | throwError "long"
    let l ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) l)
    match_expr l with
    | List.cons _ a l =>
      let num (x : Lean.Name) : MetaM ℕ := do
        let y ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← mkAppM x #[a]))
        let some n ← (evalNat y).run | throwError "no number {y}"
        pure n
      return (← num ``Prod.fst, ← num ``Prod.snd) :: (← go fuel l)
    | List.nil _ => pure []
    | _ => throwError "no list {l}"
  let v := toExpr (← go 999 l)
  unless ← isDefEq r v do throwError "other labels: {v}"
  g.assign (← mkExpectedTypeHint (← mkEqRefl v) (← mkEq l v))
/-- Reads sums and products of tensors that are seen. -/
macro "sees" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact Sees.left (by assumption) | exact Sees.left (Sees.left (by assumption)) | exact Sees.left (Sees.left (Sees.left (by assumption)))
  | exact Sees.ofNat | exact Sees.natCast | exact Sees.intCast | apply Sees.pow | apply Sees.sub | apply Sees.add | apply Sees.mul | apply Sees.neg)
end Readable.Direct.Once
