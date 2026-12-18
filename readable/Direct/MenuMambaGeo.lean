-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of state space blocks, and tensors at earlier tokens. -/
import Direct.MenuKinds
import Direct.MenuScene
import Direct.Twins.MenuStateSpace
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Function Finset
open KL.Super.Hybrid (head)
open Nemotron (tok)
variable [Setting] [M : Outline] [Bd : Hybrid.Bounds] [Super.Hybrid.Shape] [S : Scene] [Classy S.B]
abbrev gA : Axes := Readable.bare [Bd.group]
abbrev hA : Axes := Readable.bare mixerHeads.tail
abbrev moved : Axis → Axis := newName text keys
/-- **The scene's variables on the text's axes.** σ leads from a token's variables to those of its keys. -/
class Geo where
  (keyed : Dict) (σ : Var → Var)
  far : S.far = Hybrid.far
  bits : positionBits = 10 + S.m ∧ S.m ≤ 7 ∧ (S.far = false → S.m ≤ 3)
  group : Listed [(S.g, gA)] [8, 210] ["group", "upper"]
  member : Bd.member = boundedOf "member0" 8 ∧ head.top = 15
  listed : Listed keyed [211, 212, 4, 5] ["keyupper", "keyslot", "keyspan", "key"]
  (vars : keyed.vars = S.keys) (axes : keyed.axes = keys)
  text : Names text ["upper", "slot", "span", "pos"] ∧ sizes text = sizes keys
  top : ∀ v, (σ v).top = v.top
  fixed : ∀ v, v.name ∉ [1, 2, 3, 210] → σ v = v
  moves : ∀ y ∈ (S.g, gA) :: Seats.dict S.B, (σ y.1, y.2.map moved) ∈ keyed ++ (S.g, gA) :: Seats.dict S.B
  earlier : ∀ fs e, (∀ v ∈ fs, v.name ∉ [1, 2, 3, 210]) → vals e (S.earlier fs) = vals (e ∘ σ) (tok S.B (S.g :: fs))
  free : ∀ fs, varsOf (S.earlier fs) ⊆ S.keys ++ varsOf (tok S.B (S.g :: fs))
  masked : Bd.group.masks ≠ []
attribute [instance] Geo.listed
variable [G : Geo] {D E : Dict}
instance {vs l} [y : Listed D vs l] : Listed ((S.g, gA) :: D) (8 :: 210 :: vs) ("group" :: "upper" :: l) :=
  have := G.group; inferInstanceAs (Listed ([(S.g, gA)] ++ D) ([8, 210] ++ vs) (["group", "upper"] ++ l))
theorem hA_eq : hA = [axis "member0" 8, axis "member1" 2] := by simp only [hA, mixerHeads, List.tail_cons, G.member.1]; rfl
instance : Names hA ["member0", "member1"] := by rw [hA_eq]; infer_instance
instance : Stands head hA 9 := ⟨rfl, by rw [hA_eq, G.member.2]; rfl⟩
instance : Names gA ["group", "upper"] := by simpa [Dict.axes] using G.group.names
instance : Names text ["upper", "slot", "span", "pos"] := G.text.1
instance : Names keys ["keyupper", "keyslot", "keyspan", "key"] := G.axes ▸ G.listed.names
instance : Name window "window" := ⟨rfl, rfl, rfl⟩
instance : Name edge "edge" := ⟨rfl, rfl, rfl⟩
instance : Name mark "mark" := ⟨rfl, rfl, rfl⟩
instance : Stands Nemotron.Axis.channel headChannels 10 := stands
instance : Stands Nemotron.Axis.side [side] 11 := stands
instance : Stands Nemotron.Axis.state states 12 := stands
instance : Stands Nemotron.Axis.mark [mark] 14 := stands
instance : Stands Nemotron.Axis.tap [tap] 7 := stands
instance : Stands KL.Super.Axis.edge [edge] 29 := stands
instance : Stands KL.Super.MambaRules.window [window] 67 := stands
abbrev cD : Var × Axes := (Nemotron.Axis.channel, headChannels)
abbrev sideD : Var × Axes := (Nemotron.Axis.side, [side])
abbrev stateD : Var × Axes := (Nemotron.Axis.state, states)
abbrev markD : Var × Axes := (Nemotron.Axis.mark, [mark])
abbrev edgeD : Var × Axes := (KL.Super.Axis.edge, [edge])
abbrev windowD : Var × Axes := (KL.Super.MambaRules.window, [window])
/-- On a token's group and these further axes. -/
abbrev atG (E : Dict) : Dict := (S.g, gA) :: E ++ Seats.dict S.B
abbrev onHeads (E : Dict := []) : Dict := atG ((head, hA) :: E)
/-- One dictionary lies in another. -/
macro "part_of" : tactic => `(tactic| (
  simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons_subset, List.append_subset, List.mem_cons, List.mem_append, true_or, or_true,
    true_and, and_true, List.nil_subset] <;> (repeat' with_reducible apply And.intro) <;> repeat with_reducible first
    | exact List.Subset.refl _ | exact List.subset_append_left .. | apply List.subset_cons_of_subset | apply List.subset_append_of_subset_right))
/-- A zone of state space blocks. -/
class Zn (Z : Zone) : Prop extends KindZone Z where
  (group : Z.Marks [Bd.group]) (member : Z.Marks [Bd.member]) (text : ∀ u ∈ text ++ keys, ∀ i, Z.live u i)
attribute [instance] Zn.group Zn.member
variable {Z : Zone} [Zn Z] {x : Both} {a : Tensor.V} {f : Env → ℤ} {K : Masks} {η : Place} {e : Env} {z : Spec.Ex}
instance : Z.Marks mixerHeads := have := KindZone.marks (Z := Z) [axis "member1" 2]; by unfold mixerHeads; infer_instance
instance : Z.Marks [window] := KindZone.marks _
instance : Z.Marks [edge] := KindZone.marks _
instance : Z.Marks [mark] := KindZone.marks _
theorem ok_σ (h : Ok e) : Ok (e ∘ G.σ) := fun v => G.top v ▸ h (G.σ v)
theorem still (E : Dict) {vs l} [y : Listed E vs l]
    (h : (∀ n ∈ vs, n ∉ [1, 2, 3, 210]) ∧ ((l ++ ["upper", "slot", "span", "pos"]).map stem).Nodup := by decide +kernel) :
    ∀ q ∈ E, (G.σ q.1, q.2.map moved) = q := fun q m => by
  have := y.names
  refine Prod.ext (G.fixed _ (h.1 _ (y.vars.subset (List.mem_map_of_mem m)))) ((List.map_congr_left fun u i => ?_).trans (List.map_id _))
  exact (newName_cases ..).resolve_right fun c => Names.disjoint E.axes text h.2 u (List.mem_flatMap.2 ⟨q, m, i⟩) (List.of_mem_zip c).1
/-- **At the keys.** -/
theorem _root_.Readable.Direct.Zoned.earlier (h : Zoned Z x (atG E) a f) (s : ∀ q ∈ E, (G.σ q.1, q.2.map moved) = q) :
    Zoned Z x (G.keyed ++ atG E) (earlier.V a) fun e => f (e ∘ G.σ) := by
  have t : Bare text := Names.bare; have k : Bare keys := Names.bare
  refine Zoned.rename (D := (atG E).map fun q => (G.σ q.1, q.2)) (h.pull (· ∘ G.σ) (fun η e m => ⟨m.range, ok_σ m.ok, fun q i => ?_⟩) ?_)
    (by rwa [bare_eq t]) (by rwa [bare_eq k]) (fun _ => size_of_zip G.text.2) ?_ fun p m i _ => Zn.text _ (List.mem_append_left _ (bare_eq t ▸ (List.of_mem_zip m).1)) i
  · simpa only [G.top, comp_apply] using m.same _ (List.mem_map_of_mem i)
  · simp [Dict.axes, List.flatMap_map]
  · rw [bare_eq t, bare_eq k, List.forall_mem_map]; intro q m
    have := G.moves q; have := s q
    simp only [List.cons_append, List.mem_cons, List.mem_append] at *; grind
theorem bits_earlier {n fs} (h : ∀ v ∈ fs, v.name ∉ [1, 2, 3, 210] := by decide) :
    (Cell.mk n (tok S.B (S.g :: fs))).bits x.W (e ∘ G.σ) = (Cell.mk n (S.earlier fs)).bits x.W e := by
  funext k; simp only [Cell.bits, G.earlier fs e h]
theorem keys_free : ∀ u ∈ G.keyed.axes, ∀ i, Z.live u i := fun u m => Zn.text u (List.mem_append_right _ (G.axes ▸ m))
omit G [Zn Z] in
/-- Masks on free axes are 1. -/
theorem val_sumsK (F : Fit' K Z x E) (V : E.Valid) (l : ∀ u ∈ E.axes, ∀ i, Z.live u i) (up : Z.up) (o : Ok e) :
    (K.sums (z.sums E.vars)).val x.W e = Spec.summed E.vars ((K.sums z).val x.W) e := by
  induction E generalizing e with
  | nil => rfl
  | cons q E ih =>
    refine sum_congr rfl fun j hj => ?_
    have u := o.update (v := q.1) (Nat.le_of_lt_succ (mem_range.1 hj))
    obtain ⟨η, m⟩ := (V.sub (D := [q]) (by simp)).place u
    rw [Masks.val_masked, F.gates q (.head _) up η _ m, if_pos (show Z.Along q.2 η from fun v i => l v (List.mem_append_left _ i) _), one_mul]
    exact ih (F.mono (List.subset_cons_self ..)) V.tail (fun v i => l v (by simp only [Dict.axes, List.flatMap_cons, List.mem_append]; exact .inr i)) u
end Readable.Direct.Mamba
