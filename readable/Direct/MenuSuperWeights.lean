-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The weights of a layer of the hybrid family. -/
import Direct.MenuSuperSpec
import Direct.MenuFit
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open Readable.Menu.Hybrid
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] {B : Batch} [S : Classy B] [Menu.Reach] {layer : String} {i : ℕ}
attribute [local instance] superBounds SuperCut.cut
theorem Does.reading {α : Type} {L : List α} {nm : α → String} {n : α → Nm} {g : α → List Axes} {A : α → Axes} (b : ∀ q ∈ L, Booked.on (nm q) (n q) (g q) (A q) ∧ ∀ u ∈ A q, 1 < u.size ∨ u.masks = []) :
    Does (L.mapM fun q => weight.V (nm q)) fun ws l => ((∀ v ∈ l, v.Inside) ∧ ws.map (·.name) = L.map nm) ∧
      Tells (fun _ => True) l [] (fun _ => True) [] fun x => List.Forall₂ (fun q w => NamedOn x (n q) (g q) (A q) w) L ws := by
  induction L with
  | nil => exact .pure ⟨⟨nofun, rfl⟩, .nil fun _ _ => .nil⟩
  | cons q L ih =>
    obtain ⟨b, c⟩ := List.forall_mem_cons.1 b
    rw [List.mapM_cons]
    exact .one Does.weight' fun w h => (ih c).bind fun ws l k => .pure ⟨⟨by simpa [Event.Inside] using k.1.1, by rw [List.map_cons, h.1, k.1.2]; rfl⟩,
      .weightOn h.2.1 (h.1 ▸ b.1) b.2 (h.2.2.2.2 _ _ _ b.1) ((k.2.append (fun _ _ => trivial) (fun _ => id) (.nil fun x z => .cons z.1.2 z.2)).mono
        (fun _ => id) .rfl (by simp) fun _ => id)⟩
include S in
theorem Does.declared : Does (Hybrid.declared.V i) fun ws l => l = [] ∧ ws.map (·.name) = (superWeights layer).map fun q => s!"layer{i}/super/{q.1}" := by
  have all {α β : Type} {L : List α} {f : α → RV (List β)} {φ : β → String} {g : α → List String} (h : ∀ y ∈ L, Does (f y) fun z l => l = [] ∧ z.map φ = g y) :
      Does (L.flatMapM f) fun z l => l = [] ∧ z.map φ = L.flatMap g := by
    induction L with
    | nil => exact .pure ⟨rfl, rfl⟩
    | cons y L ih =>
      rw [List.flatMapM_cons]
      exact (h y (.head _)).bind fun _ _ p => (ih fun y m => h y (.tail _ m)).bind fun _ _ q => .pure ⟨by rw [p.1, q.1]; rfl, by rw [List.map_append, p.2, q.2]; rfl⟩
  refine .made makes_superByte fun _ _ => (all (g := fun y => y.2.map fun q => s!"layer{i}/super/{q.1}") fun y _ => .made makes_view fun m _ => ?_).mono fun _ _ h => ⟨h.1, h.2.trans rfl⟩
  refine (Does.mapM (S := fun q z l => l = [] ∧ z.name = s!"layer{i}/super/{q.1}") fun q _ => .pure ⟨rfl, rfl⟩).mono ?_
  rintro _ _ ⟨_, rfl, rfl, h⟩
  generalize y.2 = L at h; induction h <;> simp_all [-List.flatMap_eq_nil_iff]
variable [Y : LayerNo layer i]
def allAxes (layer : String) : Axes := channels ++ routedNeurons ++ sharedNeurons ++ headChannels ++ states ++ entries ++ quarters ++ inQuarter ++
  [boundedOf "group" 8, boundedOf "member0" 8, axis "member1" 2, side, tap, three, boundedOf "query0" 4, axis "query1" 4, boundedOf "key_head" 32, home, owner,
    boundedOf "expert" 64, strand, axis "eighth" 8, superByte layer]
include S
theorem listed : ∀ q ∈ superWeights layer, (q.2.2.2 = q.2.2.1.flatten ∧ q.2.2.2 ⊆ allAxes layer) ∧
    ((∃ a ∈ q.2.2.2, a.masks ≠ []) ∨ ∀ a ∈ q.2.2.2.head?, 1 < a.size) ∧ q.2.1 ∈ ["state_space", "attention", "experts", "narrow", "wide"] := by
  have a : ∃ a ∈ channels, a.masks ≠ [] := by rw [S.channels]; exact ⟨_, .head _, nofun⟩
  have b {s n} : (boundedOf s n).masks ≠ [] := nofun
  have c : (axis "eighth" 8).size = 8 := rfl
  simp only [superWeights, List.flatMap_cons, List.flatMap_nil, List.map, List.cons_append, List.nil_append, List.append_nil, List.forall_mem_cons, true_and]
  (repeat' apply And.intro) <;> first | decide | (simp +contextual [allAxes, D, List.subset_def, Bounds.group, Bounds.member, Bounds.query, Bounds.keyHead, Bounds.expert, or_imp]; done) |
    simp [D, Bounds.group, Bounds.member, Bounds.query, Bounds.keyHead, Bounds.expert, or_and_right, exists_or, a, b, c]
/-- The weight with this key. -/
def keyed (layer : String) (all : List Atom.V) (key : String) : Tensor.V := (all.find? (·.name = s!"{layer}/super/{key}")).get!
theorem Does.weights (b : BookedAt id layer "super" (256 + (i + 1)) (superWeights layer)) :
    Does (Hybrid.declared.V i >>= fun l => l.mapM (weight.V ·.name)) fun all l => (∀ v ∈ l, v.Inside) ∧
      Tells (fun _ => True) l [] (fun _ => True) [] (Weights layer i (keyed layer all)) := by
  have marks q (m : q ∈ superWeights layer) : (zone layer q.2.1).Marks (laidOn (kindOf layer q.2.1) q.2.2.2) := by
    obtain ⟨⟨-, s⟩, big, k⟩ := listed q m
    have : Switch layer "super" q.2.1 := O.switches ⟨_, .tail _ (.tail _ (.head _)), rfl, List.Subset.trans (by decide) (List.Subset.refl _) k⟩
    have : (zone layer q.2.1).Marks (allAxes layer) := by unfold allAxes; infer_instance
    have := Zone.Marks.sub (Z := zone layer q.2.1) s
    exact marks_laidOn big
  have nm (key : String) : s!"layer{i}/super/{key}" = s!"{layer}/super/{key}" := by rw [Y.name]; rfl
  have nm' (key : String) : s!"{layer}/{"super"}/{key}" = s!"{layer}/super/{key}" := by simp [toString, String.append_assoc]
  refine (Does.declared (layer := layer)).bind fun ws _ ⟨e, h⟩ => ?_
  rw [e, show ws.mapM (weight.V ·.name) = (ws.map (·.name)).mapM weight.V by rw [List.mapM_map]; rfl, h, List.mapM_map]
  refine (Does.reading fun q m => ⟨(nm _).trans (nm' _).symm ▸ b q m, (marks q m).sized.2⟩).mono fun all l k => ⟨k.1.1, k.2.1, fun x z q m => ?_⟩
  have := marks q m
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
  have f := k.2.2 x z; have len := f.length_eq
  have nd : ((superWeights layer).map fun q => s!"layer{i}/super/{q.1}").Nodup :=
    by simpa only [List.map_map, Function.comp_def] using (show ((superWeights layer).map Prod.fst).Nodup from of_decide_eq_true (by rfl)).map (f := fun k => s!"layer{i}/super/{k}") fun _ _ => (String.append_right_inj _).1
  have name j (lt : j < all.length) : all[j].name = s!"layer{i}/super/{((superWeights layer)[j]'(len ▸ lt)).1}" := by
    have := List.getElem_of_eq k.1.2 (i := j) (by simpa); rwa [List.getElem_map, List.getElem_map] at this
  have : all.find? (·.name = s!"{layer}/super/{(superWeights layer)[j].1}") = some (all[j]'(len ▸ lt)) := by
    refine List.find?_eq_some_iff_getElem.2 ⟨by simp only [name, nm, decide_true], j, _, rfl, fun r h => ?_⟩
    have := (List.pairwise_iff_getElem.1 nd) r j (by simp; omega) (by simpa) h
    simpa [name, ← nm] using this
  rw [keyed, this]
  exact (f.get lt (len ▸ lt)).weighs (by rw [bare_laidOn]; exact (congrArg _ (listed _ m).1.1).trans List.map_flatten)
end Readable.Direct.Super
