-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The neurons' tables on axes with masks are those of KL.Ints. -/
import Direct.ZoneGadgets
import Direct.Twins.Layer
import Direct.LayerMath
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Finset Function
open Ints (held stages)
section
variable (i : ℕ) (half : String) (ixs : List Spec.Ix) (g : Spec.Ix)
def neuronCell : Spec.Cell := Ints.cell i (half ++ "neurons") ixs
def neuronForm (f : ℕ) : Spec.Ex := let coef k := Ints.weight i ("words/" ++ half ++ "silu") [g, .num f, .num k]
  coef 0 + .upTo 42 fun k => coef (k + 1) * (neuronCell i half ixs).plane k
/-- Ints.neurons on any indices, with curves by g. -/
def neuronTab (gate : Spec.Ex) : Tab := let t := neuronCell i half ixs; let kept key := held i (half ++ key) ixs; let form := neuronForm i half ixs g
  Ints.tab t 64 (["a", "b", "s", "h"].map (half ++ ·)) ((96 * gate - (1 + Ints.weight i ("words/" ++ half ++ "times") [g]) * Ints.stepValue t 28 stages) ::
    (kept "a" - form 0) :: (kept "b" - form 1) :: (kept "s" - (kept "a" * kept "b" + form 2)) ::
    (Ints.pow2 22 * kept "h" - (kept "s" * kept "u" + Ints.pow2 21 - t.number 42 22)) :: Ints.stepRules t 28 stages) [Ints.whole i (half ++ "h") ixs]
theorem neurons_tab (B j gate) : Ints.neurons B i half g j gate = neuronTab i half (B.token ++ [g, j]) g gate := rfl
def neuronNames : List Nm := ["u", "neurons", "a", "b", "s", "h"].map fun key => ⟨.cell, i, half ++ key⟩
end
def steps27 : Ten.Steps := ⟨27, stages, 22⟩
theorem stepRules_ten {t} : ∀ l first, Ints.stepRules t first l = Ten.stepRules t 27 first l
  | [], _ => rfl | _ :: l, _ => congrArg (_ :: ·) (stepRules_ten l _)
theorem stepValue_ten {t} : ∀ l first, Ints.stepValue t first l = Ten.stepValue t 27 first l
  | [], _ => rfl | _ :: l, _ => congrArg (_ + ·) (stepValue_ten l _)
theorem planar_stepValue {t} : ∀ l first, Planar t (Ints.stepValue t first l)
  | [], _ => by simp [Ints.stepValue] | _ :: l, _ => by simp [Ints.stepValue, planar_stepValue l]
theorem touches_stepValue {t} : ∀ l first, Touches t (Ints.stepValue t first l)
  | [], _ => Touches.plane.right.2.1.right.2.2 | _ :: l, _ => (touches_stepValue l _).right.1
theorem entry_steps {t} : ∀ l first, (∀ q ∈ l, 0 < q.1) → ∀ z ∈ Ints.stepRules t first l, Entry t z
  | [], _, _ => nofun
  | q :: l, _, h => List.forall_mem_cons.2 ⟨.mul (by simp) (Touches.upTo (h q (.head _)) Touches.plane.right.2.2).right.2.1,
    entry_steps l _ fun p m => h p (.tail _ m)⟩
variable [Setting] [Booked] {t : Grid.V} {Z : Zone} {x : Both} {D : Dict} {K : Masks} {A : Axes} {a : Tensor.V} {y : Atom.V} {f g : Env → ℤ} {η e}
/-- The entry constraint of stage k. -/
def stageProduct (t : Grid.V) (S : Ten.Steps) (k : ℕ) : Tensor.V × Tensor.V :=
  let steps := (S.stages.map (·.1)).splitLengths (Tensor.bits.V (t.run (S.left + 1) (stepSizes S.stages).length))
  let ends := S.stages.map (·.2) ++ [S.left]; let sign := t.run S.left 1
  (added.V ((steps.getD (k + 1) [] ++ Tensor.bits.V (Tensor.slice.V (t.run 0 S.left) ends[k]! ends[k + 1]!)).map (· - sign)),
    added.V ((steps.getD k []).map (1 - sign - ·)))
theorem entersOn_stage {S : Ten.Steps} (ok : S.ok) (w : S.planes ≤ t.table.width) {k} (lt : k < S.stages.length) :
    EntersOn t [.entry t [stageProduct t S k]] ([stepRule · S.left (S.left + 1) S.stages k]) := by
  obtain ⟨a, b⟩ := fits_ends (of_decide_eq_true ok).2.2.2.2.2 lt
  have ends (j) (h : j ≤ S.stages.length) : (S.stages.map (·.2) ++ [S.left])[j]! = (S.stages.getD j (0, S.left)).2 := by
    rcases h.lt_or_eq with h | rfl <;> simp [*]
  have size (j) : (S.stages.map (·.1)).getD j 0 = (S.stages.getD j (0, S.left)).1 := by simp; cases S.stages[j]? <;> rfl
  have next (j) : ((S.stages.map (·.1)).take (j + 1)).sum = ((S.stages.map (·.1)).take j).sum + (S.stages.getD j (0, S.left)).1 := by
    rw [← size, List.take_add_one, List.sum_append]; simp; cases S.stages[j]? <;> rfl
  have most (j) : ((S.stages.map (·.1)).take j).sum ≤ (S.stages.map (·.1)).sum := (List.take_sublist ..).sum_le_sum (by simp)
  unfold Ten.Steps.planes at w
  refine .product fun Z x D c s => ?_
  have one (j) (h : j < t.table.width) : Zoned Z x D (t.run j 1) fun e => c.bits x.W e j := .ofPlane s h
  have sign := one S.left (by omega); have := next (k + 1); have := next k; have := most (k + 1 + 1)
  rw [ends k lt.le, ends _ lt, length_stepSizes, bits_run w, splitLengths_range, splitLengths_range, slice_run (by omega), bits_run (by omega),
    size, size, min_eq_left b, List.map_append, List.map_map, List.map_map, List.map_map]
  refine ⟨_, _, .added' (List.rel_append (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun j m => (one _ ?_).sub sign)))
    (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun j m => (one _ ?_).sub sign)))),
    .added fun j m => (Zoned.ofNat.sub sign).sub (one _ ?_), fun e => ?_⟩
  iterate 3 have := List.mem_range.1 m; omega
  simp [stepRule, sum_map_range, Function.comp_def, add_assoc, -List.map_take, next, -List.getD_eq_getElem?_getD]
theorem Does.storedReach (n groups) {name} (u : Fitted A) :
    Does (StateT.lift (Readable.stored.V name a A)) fun y l => l = [.kept y n groups] ∧ y.reach = 92 ∧ Stores y A a :=
  step fun _ _ _ => (gives_stored' u).bind fun _ _ _ ⟨h, r, ⟨_, _, e⟩, k⟩ => .pure ⟨⟨⟨h.1.1 ▸ h.1.2, r⟩, rfl⟩, e ▸ rfl, h, k⟩
theorem Zoned.ofVal {φ : Place → F} (b : Bordered y A) (h : Val y x.θ fun η => ind (Alive A η) * φ η) (l : Z.Lights D (Bounds' A))
    (s : ∀ η e, Match D η e → Z.In D η → φ η = g e) : Zoned Z x D y g :=
  ⟨⟨h.1, fun η e m i => (h.2 η m.range).trans (by dsimp only; rw [ind_pos (l.alive b.1.2 m.range i), one_mul, s η e m i])⟩, l.mono (fun _ => id) fun _ _ => b.bears.1⟩
theorem Eqs.same_at (h : Eqs Z x D a f) (h' : Eqs Z x D a g) (m : Match D η e) (i : Z.In D η) : Spec.prime ∣ f e - g e := by
  rw [← cast_zero, Int.cast_sub, ← h.2 η e m i, h'.2 η e m i, sub_self]
/-- For a stored quotient. -/
theorem Eqs.quotient_at {k : ℕ} (h : Eqs Z x D a f) (s : Stores y A (a / (2 ^ k : ℕ))) (l : Z.Lights D (Bounds' A)) :
    (y : Tensor.V).Fair ∧ (Eqs Z x D y g → Match D η e → Z.In D η → Spec.prime ∣ 2 ^ k * g e - f e) := by
  have p : ((2 ^ k : ℕ) : F) ≠ 0 := by simpa using fun z => absurd z two_ne
  have := s.2 _ _ ((Val.self (θ := x.θ) h.1).div p)
  refine ⟨this.1, fun u m i => ?_⟩
  have v := this.2 η m.range; dsimp only at v
  rw [ind_pos (l.alive s.1.1.2 m.range i).many, one_mul, h.2 η e m i, u.2 η e m i, eq_div_iff p] at v
  rw [← cast_zero]; push_cast at v ⊢; rw [← v]; ring
theorem NamedOn.of {n groups} (c : Called x n groups y) (s : Stores y A a) (G : a.Fair) : NamedOn x n groups A y := ⟨c, s.1, .stores s G⟩

variable [Outline] (K) (Z) (D) (i : ℕ) (half : String) (T N G : Axes) (γ : Var) (ixs : List Spec.Ix) (cuts : List Axes)
/-- Neurons N by tokens T, with curves on the axes G. -/
structure Neural (K : Masks) (Z : Zone) (D : Dict) (i : ℕ) (half : String) (T N G : Axes) (γ : Var) (ixs : List Spec.Ix) (cuts : List Axes) : Prop where
  (valid : D.Valid) (spells : Spells D ixs cuts) (laid : cuts.flatten.Perm (Readable.bare (T ++ N)))
  (spans : ∀ C, C.Perm (T ++ N) → Z.Spans D C) (sized : Sized (T ++ N) ∧ ∀ a ∈ T ++ N, 1 < a.size ∨ a.masks = [])
  (tokens : ∃ l, T = Model.card :: l) (four : ∃ a b c d, N = [a, b, c, d] ∧ d.masks = [])
  (group : G ⊆ N ∧ (γ, Readable.bare G) ∈ D ∧ γ ∈ varsOf ixs)
  far : (three :: axis "form" 4 :: axis "plane42" 43 :: Readable.bare (T ++ N)).Nodup
  (exact : Exactly K D (varsOf ixs)) (fresh : ∀ v ∈ varsOf ixs ++ K.switch.free, v.name ≠ 94)
  stored : ∀ key ∈ ["u", "a", "b", "s", "h"], K.stored ⟨.cell, i, half ++ key⟩
/-- The words of the curves. -/
def Curved (silu times : ℕ → F) (x : Both) : Prop := ∀ j ≤ γ.top, (x.W ⟨.weight, i, "words/" ++ half ++ "times"⟩ [j] : F) = times j ∧
  ∀ f < 3, ∀ k < 43, (x.W ⟨.weight, i, "words/" ++ half ++ "silu"⟩ [j, f, k] : F) = silu (43 * (3 * j + f) + k)
/-- The rules of a half: its up sums u, its table, and the promise on h. -/
def Fires (y u : Spec.Ex) (x : Both) : Prop := x.Zero (K.rule (held i (half ++ "u") ixs - u)) ∧ Dimmed K x (neuronTab i half ixs (.on [γ]) y).own ∧
  (x.honest → x.Within (honest ⟨.cell, i, half ++ "h"⟩ ixs 23))
variable {K Z D i half T N G γ ixs cuts}
theorem Does.activationOn (n : Neural K Z D i half T N G γ ixs cuts) {name gate up} {times : Atom.V} {curves : Axis → V Tensor.V} {silu τ}
    (y u : Spec.Ex) (vars : (y.free ⊆ varsOf ixs ∧ u.free ⊆ varsOf ixs) ∧ K.head (96 * y) = none)
    (c : let C := G ++ [three, axis "plane42" 43]
      Makes (curves (axis "plane42" 43)) fun a => ∃ b : Atom.V, a = b ∧ ShowsOn b C fun η => silu (index (Readable.bare C) η))
    (ht : ShowsOn times G fun η => τ (index (Readable.bare G) η)) :
    Does (activation.V name T N stages 27 22 curves times gate up) fun r l => ((∀ v ∈ l, v.Inside) ∧ Bordered r.2 (T ++ N)) ∧
      Tells (fun x => (Fit' K Z x D ∧ Curved i half γ silu τ x) ∧ Zoned Z x D gate ((K.sums y).val x.W) ∧ Eqs Z x D up ((K.sums u).val x.W)) l
        (neuronNames i half) (Fires K i half γ ixs y u) [K.tab (neuronTab i half ixs (.on [γ]) y)]
        (NamedOn · ⟨.cell, i, half ++ "h"⟩ cuts (T ++ N) r.2) := by
  obtain ⟨n0, n1, n2, n3, rfl, lane⟩ := n.four; obtain ⟨T, rfl⟩ := n.tokens
  set A := Model.card :: T ++ [n0, n1, n2, n3] with hA
  have V := n.valid; have sp := n.spells; have fit := n.sized.1.1; have sA := n.spans A .rfl
  have far := n.far; simp only [List.nodup_cons, List.mem_cons, not_or] at far
  obtain ⟨⟨x1, x2, x3⟩, ⟨x4, x5⟩, x6, nd⟩ := far
  have cov {C : Axes} (p : C.Perm (Readable.bare A)) : Covers cuts C :=
    have q := n.laid.trans p.symm; ⟨n.laid.nodup_iff.2 nd, q.subset, fun _ m _ => q.symm.subset m⟩
  have keep (key : String) {a} := Does.storedReach (a := a) (name := name ++ key) ⟨.cell, i, half ++ key⟩ cuts fit
  unfold activation.V
  refine .one (keep "u") fun U ⟨_, Uh⟩ => .one (.tableOn ⟨.cell, i, half ++ "neurons"⟩ cuts (fit.sub ?_) (by simpa [Unmasked] using lane))
    fun t ⟨F, ts, _⟩ => ?_
  · intro a m; simp at m ⊢; tauto
  have w : t.table.width = 64 := F.width
  have P : (Grid.sized.V t).Perm A := by
    rw [ts]; simpa [A] using List.perm_append_comm_assoc [n0, n1] T [n2, n3]
  have P' : (Grid.axes.V t).Perm (Readable.bare A) := (bare_masked.trans F.fair.axes.2.1.unmasked.bare) ▸ P.map _
  have sT := n.spans _ P
  have e4 : Grid.field.V t "rest" = t.run 42 22 := F.field _
  have e3 : Grid.field.V t "steps" = t.run (27 + 1) (stepSizes stages).length := F.field _
  have e2 : Grid.field.V t "sign" = t.run 27 1 := F.field _
  have e1 : Grid.field.V t "left" = t.run 0 27 := F.field _
  simp only [e1, e2, e3, e4]
  refine (Does.forIn (fun done _ log => log = done.flatMap fun q => [.entry t [stageProduct t steps27 q.2]]) rfl ?_).bind ?_
  · rintro done ⟨stage, k⟩ rest _ _ e rfl
    have := List.mem_zipIdx_iff_getElem?.1 (e ▸ List.mem_append_right done List.mem_cons_self)
    exact .one .zeroProduct fun _ _ => .pure ⟨_, rfl, by simp [stageProduct, steps27, this]⟩
  rintro _ l hl
  have E : EntersOn t l (Ints.stepRules · 28 stages) := hl ▸ (EntersOn.flatMap fun q m =>
    entersOn_stage (S := steps27) (by decide) (w ▸ by decide) (by simpa [steps27] using List.snd_lt_of_mem_zipIdx m)).congr fun c W e => by
      rw [← List.map_eq_flatMap, stepRules_ten, stepRules_eq, ← Function.comp_def (stepRule c _ _ _) Prod.snd, ← List.map_map,
        List.zipIdx_map_snd, List.length_splitLengths, List.length_map, List.range_eq_range']; rfl
  clear hl
  rw [show axis s!"plane{t.table.width - 22}" (1 + t.table.width - 22) = axis "plane42" 43 by rw [w]; rfl]
  have b2 : Bare ([three] ++ [axis "form" 4]) ∧ Bare [axis "form" 4, axis "plane42" 43] := by unfold Bare; decide
  have e : Readable.bare [three, axis "plane42" 43] = [three, axis "plane42" 43] := rfl
  have far := n.far.of_cons; have ps : (axis "plane42" 43).size = 43 := rfl; have fs : (axis "form" 4).size = 4 := rfl
  generalize axis "plane42" 43 = plane, axis "form" 4 = form at *
  generalize hL : (List.range 27).map (2 ^ ·) ++ (-(2 ^ 27 + (stepSizes stages).sum : ℕ) : ℤ) :: (stepSizes stages).map (↑) = L
  generalize hR : List.replicate (3 * plane.size + 1) 0 ++ L = R
  have z0 (k) (h : k < 130) : R.getD k 0 = 0 := by
    rw [← hR, List.getD_append _ _ _ _ (by rw [List.length_replicate]; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  have z1 (k) : R.getD (43 * 3 + (k + 1)) 0 = L.getD k 0 := by
    rw [← hR, List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega), List.length_replicate]; congr 1; omega
  have len : R.length ≠ 1 := by rw [← hR, List.length_append, List.length_replicate]; omega
  let φ (η : Place) : Direct.F := (if η form < 3 then silu (43 * (3 * index (Readable.bare G) η + η form) + η plane) else 0) +
    (1 + τ (index (Readable.bare G) η)) * (R.getD (43 * η form + η plane) 0 : ℤ)
  have inG : G ⊆ Grid.sized.V t := fun a m => P.symm.subset (List.mem_append_right _ (n.group.1 m))
  have off (a) (m : a ∉ Readable.bare A) (η j) : index (Readable.bare G) (update η a j) = index (Readable.bare G) η ∧ (t.live (update η a j) ↔ t.live η) :=
    ⟨index_congr fun b q => update_of_ne (by rintro rfl; exact m ((P.map _).subset (List.map_subset _ inG q))) ..,
      alive_congr fun b q => update_of_ne (by rintro rfl; exact m ((P.map _).subset q)) ..⟩
  refine .made (makes_mapOf b2.1 rfl) fun mp hm => .made c ?_
  rintro _ ⟨cv, rfl, hc⟩
  refine .made (makes_numbers b2.2 (absurd · len)) fun ar ha => ?_
  have h1 θ := ((hm.2 θ).on (P := t.live)).mul ((hc.on (θ := θ)).mono (Q := t.live) fun η _ p =>
    ⟨alive_append.2 ⟨Alive.sub p inG, e ▸ unmasked_bare.alive⟩, rfl⟩)
  have h2 θ := (h1 θ).summed (Q := t.live) (A := [three]) (by simp) (fun a m => b2.1 a (List.mem_append_left _ m))
    (fun η r q v _ m => ((h1 θ).2 η r q).1 v m) fun η ξ q _ e no =>
      (no ((alive_congr fun v m => e v (by simpa using fun z : v = three => x3 (z ▸ (P.map _).subset m))).2 q)).elim
  have coefs θ : HasOn t.live _ θ φ := ((h2 θ).add (((Has.ofNat (n := 1)).on.add ((ht.on (θ := θ)).mono (Q := t.live) fun η _ p =>
      ⟨Alive.sub p inG, rfl⟩)).mul (ha.2 θ).on)).congr fun η r q => by
    have : η form < 4 := fs ▸ r form (by omega)
    simp only [φ, sumOn, bare_append, index_append, off _ x3, q, ind_true, one_mul, e, index, update_self, update_of_ne (Ne.symm x1), update_of_ne (Ne.symm x2),
      volume_nil, volume_cons, mul_one, add_zero, show three.size = 3 from rfl, ps]
    refine congrArg₂ _ ?_ (by simp)
    generalize η form = j at this; interval_cases j <;> simp [sum_range_succ] <;> congr 1 <;> ring
  refine (Does.varyingOn F.fair ⟨((P'.cons _).cons _).nodup_iff.2 far, ?_, ?_⟩ (coefs 0).1 fun θ η r q => ((coefs θ).2 η r q).2).bind ?_
  · exact List.forall_mem_cons.2 ⟨b2.2 _ (by simp), List.forall_mem_cons.2 ⟨b2.2 _ (by simp), F.fair.axes.2.1⟩⟩
  · exact List.forall_mem_cons.2 ⟨by omega, List.forall_mem_cons.2 ⟨by omega, F.fair.axes.2.2⟩⟩
  rintro f _ ⟨⟨keeps, rfl⟩, hf⟩
  simp only [φ, off _ x5, off _ x6, update_self, update_of_ne x4, ps, fs, Nat.add_one_sub_one] at hf
  set c := neuronCell i half ixs; set forms := neuronForm i half ixs (.on [γ])
  have low {x} (d : Curved i half γ silu τ x) (s : SitsOn Z x D t c) (j) (lt : j < 3) : Zoned Z x D (f j) ((K.sums (forms j)).val x.W) := by
    obtain ⟨u, e, b, h⟩ := hf j
    refine e ▸ .ofVal b (h (lt.trans (by decide)) _) sT.1 fun η e m k => ?_
    have v (k) (h : k < 43) := (d _ (m.ok γ)).2 j lt k h
    simp only [forms, neuronForm, Masks.sums_add, Masks.sums_upTo, Masks.sums_mul, Masks.sums_plane, ← m.get n.group.2.1, Ex.val_add, Ex.val_upTo, Ex.val_mul,
      Ints.weight, Masks.sums_leaf, Ex.val_leaf, vals_cons, vals_nil, Ix.val_one, Ix.val_num, Cell.val_plane, Int.cast_add, Int.cast_sum, Int.cast_mul, lt, if_true]
    refine congrArg₂ _ ?_ (sum_congr rfl fun j h => ?_)
    · rw [z0 _ (by omega), v 0 (by omega)]; simp
    · have : j < 42 := mem_range.1 h; rw [z0 _ (by omega), v _ (by omega), s.2 η e m k j (by omega)]; simp [c]
  have high {x} (d : Curved i half γ silu τ x) (s : SitsOn Z x D t c) : Zoned Z x D (f 3)
      (((1 + Ints.weight i ("words/" ++ half ++ "times") [.on [γ]]) * Ints.stepValue c 28 stages).val x.W) := by
    obtain ⟨u, e, b, h⟩ := hf 3
    refine e ▸ .ofVal b (h (by decide) _) sT.1 fun η e m k => ?_
    rw [z0 _ (by omega), Ex.val_mul, stepValue_ten, ← show ∑ j ∈ range 42, L.getD j 0 * c.bits x.W e j = (Ten.stepValue c 27 28 stages).val x.W e from hL ▸ argument_val steps27]
    rw [sum_congr rfl fun j (h : j ∈ range 42) => congrArg (_ * ·) (s.2 η e m k j (by have := mem_range.1 h; omega))]
    simp only [z1, ← m.get n.group.2.1, ← (d _ (m.ok γ)).1]
    simp [Ints.weight, mul_sum, mul_assoc]
  clear hf
  refine .one .own fun _ _ => .one (keep "a") fun a ⟨_, ah⟩ => .one (keep "b") fun b ⟨_, bh⟩ => .assoc <| .one (keep "s") fun s ⟨_, sh⟩ =>
    .pure_bind <| .one (keep "h") fun h ⟨reach, hh⟩ => .one .whole fun _ _ => .pure ⟨⟨?_, hh.1⟩, ?_⟩
  · simpa [Event.Inside, or_imp, forall_and] using E.inside
  let kept key := held i (half ++ key) ixs
  let z₀ := 96 * y - (1 + Ints.weight i ("words/" ++ half ++ "times") [.on [γ]]) * Ints.stepValue c 28 stages
  let z₃ := kept "a" * kept "b" + forms 2; let z₄ := kept "s" * kept "u" + Ints.pow2 21 - c.number 42 22
  have r1 {x} (d : Curved i half γ silu τ x) (g : Zoned Z x D gate ((K.sums y).val x.W)) (q : SitsOn Z x D t c) :
      Zoned Z x D (96 * gate - f 3) ((K.sums z₀).val x.W) := (((Zoned.ofNat (k := 96)).mul g).sub (high d q)).congr fun _ _ _ _ => by
    simp [z₀, (planar_stepValue stages 28).sums K]
  have r4 {x} (d : Curved i half γ silu τ x) (q : SitsOn Z x D t c) (p : NamedOn x ⟨.cell, i, half ++ "a"⟩ cuts A a)
      (p' : NamedOn x ⟨.cell, i, half ++ "b"⟩ cuts A b) : Zoned Z x D (a * b + f 2) ((K.sums z₃).val x.W) :=
    ((p.on sp sA.1).mul (p'.on sp sA.1)).add (low d q 2 (by omega))
  have r5 {x} (q : SitsOn Z x D t c) (p : NamedOn x ⟨.cell, i, half ++ "s"⟩ cuts A s) (p' : NamedOn x ⟨.cell, i, half ++ "u"⟩ cuts A U) :
      Zoned Z x D (s * U + 2 ^ (22 - 1) - t.run 42 22) ((K.sums z₄).val x.W) :=
    ((((p.on sp sA.1).mul (p'.on sp sA.1)).add Zoned.ofNat.pow).sub (.run q w.ge)).congr fun _ _ _ _ => by simp [z₄, kept, held, Ints.pow2]
  have γi := n.group.2.2; have st := n.stored; simp only [List.forall_mem_cons] at st
  have sub (j) : (forms j).free ⊆ varsOf ixs := have u k : (Ints.weight i ("words/" ++ half ++ "silu") [.on [γ], .num j, .num k]).free ⊆ varsOf ixs := List.cons_subset.2 ⟨γi, List.nil_subset _⟩
    List.append_subset.2 ⟨u 0, fun _ m => let ⟨k, _, p⟩ := Free.upTo.1 m; List.append_subset.2 ⟨u _, .refl _⟩ p⟩
  have s0 : z₀.free ⊆ varsOf ixs := List.append_subset.2 ⟨vars.1.1, List.cons_subset.2 ⟨γi, (planar_stepValue (t := c) ..).free⟩⟩
  have s3 : z₃.free ⊆ varsOf ixs := List.append_subset.2 ⟨List.append_subset.2 ⟨.refl _, .refl _⟩, sub 2⟩
  have s4 : z₄.free ⊆ varsOf ixs := List.append_subset.2 ⟨List.append_subset.2 ⟨List.append_subset.2 ⟨.refl _, .refl _⟩, List.nil_subset _⟩,
    (Planar.number (c := c)).free⟩
  have steps := entry_steps (t := c) stages 28 (by decide)
  have bound := bound_eq reach
  refine (Tells.keptK V u sp Uh (cov .rfl) sA ⟨st.1, n.exact, vars.1.2⟩ (fun x k => ⟨k.1.1, k.2.2⟩) <|
    .tableK V sp F.fair sT (cov P') ⟨w, by decide⟩ ⟨n.exact, n.fresh⟩ (fun x k => k.1.1.1) (.entries V E sT steps n.exact (fun x k => ⟨k.1.1.1.1, k.2.2⟩) <|
    .skip (v := .chunks t keeps) ⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ _ => trivial⟩⟩ <|
    .ownK V z₀ ⟨.sub vars.2, n.exact.congr fun v => ⟨(s0 ·), ((touches_stepValue stages 28).right.2.1.right.2.2 ·)⟩⟩ F.fair sT
      (fun x k => ⟨k.1.1.1.1, (r1 k.1.1.1.2 k.1.1.2.1 k.2.2).1⟩) <|
    .keptK V (forms 0) sp ah (cov .rfl) sA ⟨st.2.1, n.exact, sub 0⟩ (fun x k => ⟨k.1.1.1.1, (low k.1.1.1.2 k.2.2 0 (by omega)).1⟩) <|
    .keptK V (forms 1) sp bh (cov .rfl) sA ⟨st.2.2.1, n.exact, sub 1⟩ (fun x k => ⟨k.1.1.1.1.1, (low k.1.1.1.1.2 k.1.2.2 1 (by omega)).1⟩) <|
    .keptK V z₃ sp sh (cov .rfl) sA ⟨st.2.2.2.1, n.exact, s3⟩ (fun x k => ⟨k.1.1.1.1.1.1, (r4 k.1.1.1.1.1.2 k.1.1.2.2 k.1.2 k.2).1⟩) <|
    .keptDiv V sp hh (cov .rfl) (fun x k => ⟨sA, (r5 k.1.1.1.2.2 k.2 k.1.1.1.1.2).1, k.1.1.1.1.1.1.1.defined' V st.2.2.2.2.1 n.exact s4⟩) <|
    .wholeOn V sp (by omega) (fun x k => k.2) (fun η p => ((alive_many n.sized.2).1 p).sub P.subset) <| .nil fun x k => k.2)
    fun _ => .masked List.mem_cons_self V F.fair sT ⟨rfl, w.symm⟩ sp ?_ fun x k => ⟨k.1.1.1.1, fun inner η e m j o => ?_⟩).mono (fun _ => id) .rfl
      (fun x _ => ?_) fun _ => id
  · refine fun z m => n.exact.sub ?_
    simp only [neuronTab, Ints.tab, List.mem_cons] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | m
    exacts [.refl _, s0, List.append_subset.2 ⟨.refl _, sub 0⟩, List.append_subset.2 ⟨.refl _, sub 1⟩, List.append_subset.2 ⟨.refl _, s3⟩,
      List.append_subset.2 ⟨.refl _, s4⟩, (steps z m).planar.free]
  · have q : SitsOn Z x D t c := Spread.on (k.2 _ List.mem_cons_self) F.fair sp sT.1; have d := k.1.1.1.2
    have get (y : Atom.V) (key) (m : key ∈ ["a", "b", "s", "h"]) (p) : Called x ⟨.cell, i, half ++ key⟩ cuts y :=
      inner (.kept y _ _) p _ rfl (List.mem_map_of_mem (List.mem_map_of_mem m))
    have a0 := low d q 0 (by omega); have a1 := NamedOn.of (get a "a" (by simp) (by simp)) ah a0.fair
    have b0 := low d q 1 (by omega); have b1 := NamedOn.of (get b "b" (by simp) (by simp)) bh b0.fair
    have c0 := r4 d q a1 b1; have c1 := NamedOn.of (get s "s" (by simp) (by simp)) sh c0.fair
    have h0 := (r5 q c1 k.1.2).1.quotient_at (η := η) (e := e) (g := (kept "h").val x.W) hh sA.1
    have h1 := Eqs.called (Z := Z) h0.1 (get h "h" (by simp) (by simp)) sp
    have := (h1.small_at m j (by split <;> omega)).1 (o (.whole t h 23) (by simp) rfl)
    refine at_iff.2 ⟨?_, List.forall_mem_singleton.2 (w ▸ (q.bits_at m j).1 (o _ List.mem_cons_self rfl)), List.forall_mem_singleton.2 ?_⟩
    · simp only [neuronTab, Ints.tab, List.map_cons, List.forall_mem_cons, List.forall_mem_map]
      exact ⟨((r1 d k.1.1.2.1 q).1.zero_at m j).1 (o (.own t _) (by simp) rfl), Ex.val_sub .. ▸ (a1.eqs sp).same_at (a0.1.stores ah sA.1).1 m j,
        Ex.val_sub .. ▸ (b1.eqs sp).same_at (b0.1.stores bh sA.1).1 m j, Ex.val_sub .. ▸ (c1.eqs sp).same_at (c0.1.stores sh sA.1).1 m j,
        Ex.val_sub .. ▸ h0.2 h1 m j, fun z p => ((steps z p).planar.sums K).symm ▸ E.own q m j (fun v p => o v (by simp [p])) z p⟩
    · revert this; rw [bound]; split <;> exact .imp (le_trans (by norm_num [Ints.whole])) (le_trans · (by norm_num [Ints.whole]))
  · simp only [Fires, masked_iff, neuronTab, Ints.tab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, bound]
    exact ⟨fun ⟨a, b, c, d, e, f, g, h, j, k⟩ => ⟨a, ⟨⟨d, e, f, g, h, c⟩, b, j⟩, k⟩, fun ⟨a, ⟨⟨d, e, f, g, h, c⟩, b, j⟩, k⟩ => ⟨a, b, c, d, e, f, g, h, j, k⟩⟩
end Readable.Direct
