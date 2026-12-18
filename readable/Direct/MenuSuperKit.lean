-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables and products of the hybrid family's blocks. -/
import Direct.MenuSuperBlock
import Direct.MenuSuperFalling
import Direct.MenuCut
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open Readable.Menu.Hybrid
open Nemotron (laid prescribed cell tok each)
open scoped Classical
variable [Setting] {K : Masks} {Z : Zone} {D : Dict} {x : Both} {a b : Tensor.V} {z : Spec.Ex} {A : Axes} {p : Part.V} {n : Nm} {g : List Axes}
  {ixs : List Spec.Ix} {fields : List (String × ℕ)} {hashed : Bool} {H H' T post post' : Known} {names names' : List Nm} {tabs : List Tab} {l l' l₀ : Log}
omit [Setting] in
theorem axes_mono {E F : Dict} (s : E ⊆ F) : E.axes ⊆ F.axes := fun _ m => let ⟨q, i, j⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨q, s i, j⟩
omit [Setting] in
theorem axes_append {E F : Dict} : (E ++ F).axes = E.axes ++ F.axes := List.flatMap_append
/-- a lies on E and R, and the weight on E and F. -/
theorem Weighs.onto [Outline] (E F R G : Dict) (w : Weighs Z x n g b) (h : Zoned Z x (E ++ R) a ((K.sums z).val x.W)) (u : E.axes ⊆ a.axes ∧ a.axes ⊆ (E ++ R).axes)
    (e : g = G.map (·.2)) (s : E ⊆ G ∧ G ⊆ E ++ F) (V : Dict.Valid (E ++ (F ++ R))) (f : Fit' K Z x E) :
    Zoned Z x (F ++ R) (times.V a b) ((K.sums ((z * .leaf n (each G.vars)).sums E.vars)).val x.W) := by
  have e' : g.flatten = G.axes := e ▸ List.flatMap_def.symm
  have s' : G ⊆ E ++ (F ++ R) := List.Subset.trans s.2 (by simp +contextual [List.subset_def, or_imp])
  refine w.times E (h.mono (by simp +contextual [List.subset_def, or_imp])) (e ▸ spells_each G rfl s') (e' ▸ axes_mono s') V f fun v => e' ▸ ⟨fun m => ⟨u.1 m, axes_mono s.1 m⟩, fun m => ?_⟩
  have nd := (V.sub (List.sublist_append_right ..)).nodup
  have p := u.2 m.1; have q := axes_mono s.2 m.2
  rw [axes_append] at p q nd; rw [List.mem_append] at p q
  exact p.elim id fun p => q.elim id fun q => ((List.nodup_append.1 nd).2.2 v q v p rfl).elim
theorem at_both {R R' : Rules} {W e} (h : Rules.At { R with zero := R.zero.map K.sums } W e) (h' : Rules.At { R' with zero := R'.zero.map K.sums } W e) :
    Rules.At { R ++ R' with zero := (R ++ R').zero.map K.sums } W e :=
  ⟨by simpa only [rules_append, List.map_append, List.forall_mem_append] using ⟨h.1, h'.1⟩, List.forall_mem_append.2 ⟨h.2, h'.2⟩, List.forall_mem_append.2 ⟨h.3, h'.3⟩⟩
variable [Booked]
theorem known_zero {zs} : Rules.known (K.rules { zero := zs }) {} x ↔ ∀ z ∈ zs, x.Zero (K.rule z) := by simp [known_iff]
theorem dimmed_laid {c w s zs} : Dimmed K x (laid c w s zs) ↔ ((x.Bits (c, w + s) ∧ Both.Dim K x (c, w + s)) ∧ Rules.known (K.rules (spareRules c w s)) {} x) ∧ ∀ z ∈ zs, x.Zero (K.rule z) := by
  simp only [masked_iff, Nemotron.laid, spareRules, known_zero, List.forall_mem_append, List.forall_mem_singleton, List.not_mem_nil, false_imp_iff, implies_true]; tauto
/-- A table with its spare planes and its own constraints, and the rest. -/
theorem Lies.table {sp zs inner} (L : Lies p n g (widthOf fields) sp l₀) (N : Lain p A fields sp hashed) (S : Berth K Z D p.grid ⟨n, ixs⟩ g)
    (h : Tends S H l names { zero := zs } {} post) (pos : 0 < widthOf fields) (s : ∀ x, H' x → Fit' K Z x D ∧ (S.Has x → H x))
    (one : hashed = false → K.tab (prescribed ⟨n, ixs⟩ (widthOf fields) sp zs inner) ∈ tabs ∧ names ⊆ inner)
    (h' : Tells (fun x => H' x ∧ (Spread x n g p.grid ∧ Unlit x n g p.grid) ∧ S.Has x ∧ post x) l' names' T tabs post') :
    Tells H' (l₀ ++ (l ++ l')) (n :: (names ++ names')) (fun x => Dimmed K x (laid ⟨n, ixs⟩ (widthOf fields) sp zs) ∧ T x) tabs post' := by
  obtain ⟨u, rfl, k⟩ := L
  rw [List.cons_append, ← List.append_assoc]
  exact (((k K Z D _ S H).append (h.mono (fun _ _ => And.left) (fun _ _ _ => id) .rfl .rfl .rfl)).table (R := laid ⟨n, ixs⟩ (widthOf fields) sp zs) ⟨N.width, by omega⟩ (by same_rules [Nemotron.laid, spareRules]) s (fun e => one (N.on.hashed ▸ e)) rfl h').mono
    (fun _ => id) .rfl (fun x _ => and_congr_left' ⟨And.left, fun h => ⟨h, fun _ _ _ => ⟨by simp, by simp, by simp⟩⟩⟩) fun _ => id
/-- The same for a hashed table, whose constraints come later. -/
theorem Lies.first {sp} (L : Lies p n g (widthOf fields) sp l₀) (N : Lain p A fields sp true) (S : Berth K Z D p.grid ⟨n, ixs⟩ g) (pos : 0 < widthOf fields)
    (s : ∀ x, H x → Fit' K Z x D) (h' : Tells (fun x => H x ∧ (Spread x n g p.grid ∧ Unlit x n g p.grid) ∧ S.Has x) l' names' T tabs post') :
    Tells H (l₀ ++ l') (n :: names') (fun x => Dimmed K x (laid ⟨n, ixs⟩ (widthOf fields) sp []) ∧ T x) tabs post' :=
  L.table (inner := []) N S (.nil (post := fun _ => True) (H := fun _ => True) fun _ _ _ => trivial) pos (fun x k => ⟨s x k, fun _ => trivial⟩) nofun
    (h'.mono (fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩) .rfl (fun _ _ => .rfl) fun _ => id)
theorem Lies.inside {w sp c} (L : Lies p n g w sp l₀) (S : Berth K Z D p.grid c g) : ∀ v ∈ l₀, v.Inside := by
  obtain ⟨u, rfl, k⟩ := L; exact List.forall_mem_cons.2 ⟨trivial, (k K Z D c S fun _ => True).calm⟩
/-- A stored tensor, whose axes are known at once. -/
theorem Does.store {c name} (S : Berth K Z D p.grid c g) (n) (z) (o : K.stored n) (free : z.free ⊆ varsOf c.ixs) (h : ∀ x, S.Has x → H x → Eqs Z x D a ((K.sums z).val x.W)) :
    Does (Part.store.V p name a) fun y l => Bordered y (Grid.sized.V p.grid) ∧ Tends S H l [n] { zero := [.leaf n c.ixs - z] } {} (S.Named · n y) := by
  refine (Does.storedOn n g S.fair.masks).mono ?_
  rintro y _ ⟨rfl, st⟩
  exact ⟨st.1, .kept (fun _ => .keptK S.valid z S.spells st (S.sized ▸ S.covers) S.spans ⟨o, S.exact, free⟩ (fun x k => ⟨k.1.1, h x k.1 k.2⟩) (.nil fun _ => And.right))
    (List.append_subset.2 ⟨fun _ => id, free⟩)⟩
/-- A constraint with the other sign. -/
theorem Tending.flipped {c} {S : Berth K Z D p.grid c g} (y z) (r : Ruly K c (y - z)) (u : p.grid.table.hashed = true)
    (h : ∀ x, S.Has x → H x → Zoned Z x D a ((K.sums (z - y)).val x.W) ∧ Wears a (Grid.sized.V p.grid)) :
    Tending S H (Part.rule.V p a) [] { zero := [y - z] } {} fun _ _ => True := by
  unfold Part.rule.V; rw [if_pos u]
  refine Does.ruled.mono ?_; rintro _ _ ⟨rfl, -⟩
  refine .zero r (fun _ => .ruled S.valid (fun x k => let ⟨q, w⟩ := h x k.1 k.2; ⟨⟨q.fair.fitted, q.spans w S.spans⟩, q.1,
    Iff.trans ?_ (k.1.1.zero S.valid r.1 (S.exactly r).2)⟩) (.nil fun _ _ => trivial)) trivial (by simp [u])
  simp only [ZeroIn, Masks.sums_sub, Ex.val_sub, dvd_sub_comm (a := Spec.prime) (b := (K.sums z).val _ _)]

/-! ## Axes -/
open KL.Super.Hybrid (d query keyHead pick expert neuron shared piece)
open KL.Super.Axis (byte quarter narrow strand eighth)
open Nemotron.Axis (c latent)
variable [Depth] [O : Orderly] [Fact Sane] [M : Outline] {B : Batch} [S : Classy B] [Menu.Reach] {layer kind : String} {i : ℕ} {st : List String}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
abbrev qD : Var × Axes := (KL.Super.Hybrid.query, Readable.bare [boundedOf "query0" 4, axis "query1" 4])
abbrev hD : Var × Axes := (keyHead, Readable.bare [boundedOf "key_head" 32])
abbrev cD : Var × Axes := (c, entries)
abbrev dD : Var × Axes := (d, Readable.bare channels)
abbrev bD : Var × Axes := (byte 3, [three])
instance : Stands c entries 18 := stands
instance : Stands eighth [axis "eighth" 8] 33 := stands
abbrev under (i : ℕ) (kind : String) (st : List String) : Masks := SuperCut.underBy (i + 1) kind st
theorem plainly : Plainly' (under i kind st) := ⟨lacks, rfl⟩
abbrev pD : Var × Axes := (pick, Readable.bare [boundedOf "pick" Depth.picks.2])
abbrev eD : Var × Axes := (expert, Readable.bare [boundedOf "expert" 64])
abbrev homeD : Var × Axes := (Nemotron.Axis.home, [home])
abbrev ownD : Var × Axes := (Nemotron.Axis.home, [owner])
abbrev nD : Var × Axes := (neuron, Readable.bare routedNeurons)
abbrev sD : Var × Axes := (KL.Super.Hybrid.shared, Readable.bare sharedNeurons)
abbrev lD : Var × Axes := (latent, quarters ++ inQuarter)
abbrev yD (layer : String) : Var × Axes := (piece, Readable.bare [superByte layer])
instance : Stands latent (quarters ++ inQuarter) 20 := stands
instance : Stands quarter quarters 15 := stands
instance : Stands narrow inQuarter 31 := stands
instance : Stands strand [Hybrid.strand] 30 := stands
theorem Weights.nth {w} (h : Weights layer i w x) (k : ℕ) (lt : k < (superWeights layer).length := by exact of_decide_eq_true rfl) : let q := (superWeights layer)[k]
    Weighs (zone layer q.2.1) x ⟨.weight, 256 + (i + 1), q.1⟩ (q.2.2.1.map Readable.bare) (w q.1) := h _ (List.getElem_mem lt)
theorem Local.axes {Z' m' D A y f} [Inner Z' m'] (h : Local Z' m' x D A y f) (E : Dict) (e : Readable.bare A = E.axes := by simp [Dict.axes]) :
    E.axes ⊆ (y : Tensor.V).axes ∧ (y : Tensor.V).axes ⊆ (E ++ Seats.dict B).axes := by
  rw [show (y : Tensor.V).axes = _ from h.bounded.1.1, bare_append, Inner.tokens (Z := Z'), e, axes_append]
  exact ⟨List.subset_append_right .., List.append_subset.2 ⟨List.subset_append_of_subset_right _ tok_axes.symm.subset, List.subset_append_left ..⟩⟩
variable [Y : LayerNo layer i]
instance {kind} [h : Fact (kind ∈ ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"])] : Switch layer "super" kind :=
  O.switches ⟨_, .tail _ (.tail _ (.head _)), rfl, h.out⟩
instance : Fact ("attention" ∈ ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"]) := ⟨by decide⟩
instance : Fact ("experts" ∈ ["layer", "state_space", "through", "narrow", "wide", "attention", "experts", "two_bytes", "three_bytes"]) := ⟨by decide⟩
theorem fit_experts (h : PlainWording x) : Fit' (under i "experts" st) (zone layer "experts") x (pD :: eD :: nD :: sD :: yD layer :: lD :: homeD :: ownD :: bD ::
    (quarter, quarters) :: (narrow, inQuarter) :: (strand, [Hybrid.strand]) :: rowDict B) :=
  ((((((((((((fit_row h (by decide)).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).plain _ _).cons h.gate_bytes.masked).cons h.gate_shared.masked).cons
    h.gate_neuron.masked).cons h.gate_expert.masked).cons h.gate_pick.masked
end Readable.Direct.Super
