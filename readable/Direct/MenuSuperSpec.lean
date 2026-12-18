-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the blocks of the hybrid family read and write. -/
import Direct.MenuKinds
import Direct.Twins.MenuHybrid
import KL.HybridBody
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Super.Hybrid (Source d)
open KL.Super.Axis (byte)
open KL.Menu (Depth)
variable [Setting] [Booked] [M : Outline] (B : Batch) [S : Classy B] [KL.Super.Hybrid.Shape]
abbrev rowDict : Dict := (d, Readable.bare channels) :: Seats.dict B
abbrev wideDict : Dict := (byte 3, [three]) :: rowDict B
abbrev rowGroups : List Axes := Seats.groups B ++ [Readable.bare channels]
/-- The tokens of all kinds, or of one. -/
def Seated (T : Axes) : Prop := T = tokens ∨ ∃ m : Menu.View, T = m.tokens ∧ m.slot.name = "slot"
/-- A number by token, with masks on slots only. -/
def ByToken (a : Tensor.V) : Prop := (a.axes ⊆ tokens ∧ ∀ v m, a.Bears v m → v = slot) ∧ (a = 0 ∨ slot ∈ a.axes)
def Stepped (x : Both) (a : Tensor.V) (f : Env → ℤ) : Prop := Tallies B x a f ∧ ByToken a
variable (Z : Zone) (m : Menu.View) (s : Menu.Stream.V)
/-- The stream has these values in the zone. -/
structure Reads (r : Source) (x : Both) : Prop where
  shape : ∃ T, Seated T ∧ Bordered s.x (T ++ channels) ∧ Bordered s.features (T ++ three :: channels)
  value : Eqs Z x (rowDict B) s.x ((r.x B).val x.W)
  features : Eqs Z x (wideDict B) s.features ((r.features B).val x.W)
  step : Eqs Z x (Seats.dict B) s.step (r.step.val x.W) ∧ ByToken s.step
/-- An atom of the kind m on these further axes. -/
structure Local (x : Both) (D : Dict) (A : Axes) (y : Atom.V) (f : Env → ℤ) : Prop where
  (on : Zoned Z x D y f) (bounded : Bordered y (m.tokens ++ A)) (off : Off x y (¬Alive (many (m.tokens ++ A)) ·))
/-- The same, once the kind m has entered it. -/
structure Entered (r : Source) (x : Both) : Prop where
  value : Local Z m x (rowDict B) channels s.x ((r.x B).val x.W)
  features : Local Z m x (wideDict B) (three :: channels) s.features ((r.features B).val x.W)
  step : Zoned Z x (Seats.dict B) s.step (r.step.val x.W) ∧ ByToken s.step
/-- The names of the stream that a block writes. -/
structure Target (code out : Nm) (x : Both) : Prop where
  code : Spread x code (rowGroups B) s.table ∧ Unlit x code (rowGroups B) s.table
  value : ∃ T, Seated T ∧ NamedOn x out (rowGroups B) (T ++ channels) s.x
/-- Step and caps have grown by these. -/
def Grown (s' : Menu.Stream.V) (step cap : Spec.Ex) (x : Both) : Prop :=
  (∀ f, Stepped B x s.step f → Stepped B x s'.step fun e => f e + step.val x.W e) ∧ Capped B s s' cap 0 x
/-- The rules of these kinds under their masks, and their tabs. -/
def known (K : String → Masks) (l : List KL.Super.Hybrid.Part) : Known := fun x =>
  (∀ P ∈ l, Dimmed (K P.kind) x P.rules) ∧ (∀ P ∈ l, ∀ z ∈ P.promised.zero, x.Zero z) ∧ (x.honest → ∀ P ∈ l, ∀ q ∈ P.promised.within, x.Within q)
def tabsOf (K : String → Masks) (l : List KL.Super.Hybrid.Part) : List Tab := l.flatMap fun P => P.tabs.map (K P.kind).tab
/-- **The action writes the stream s.** -/
def Ends (H : Known) (act : RV Menu.Stream.V) (names : List Nm) (R : Known) (tabs : List Tab) (step cap : Spec.Ex) : Prop :=
  Does act fun s' l => ((∀ v ∈ l, v.Inside) ∧ s.But s' 1) ∧ Tells H l names R tabs (Grown B s s' step cap)
/-- A weight in a zone, with an index for each group of axes. -/
structure Weighs (x : Both) (n : Nm) (g : List Axes) (a : Tensor.V) : Prop where
  axes : a.axes = g.flatten ∧ a.terms.length = 1
  on : ∀ D ixs, Spells D ixs g → g.flatten ⊆ D.axes → Zoned Z x D a ((Spec.Ex.leaf n ixs).val x.W)
  dark : Dark Z x a g.flatten
  sized : Z.Marks (Tensor.sized.V a false)
abbrev Act := Menu.View → (String → Tensor.V) → Menu.Stream.V → Menu.Stream.V → RV Menu.Stream.V
section
variable [Depth]
attribute [local instance] superBounds
abbrev zone (layer kind : String) : Zone := zoneAt layer (Up layer "super" kind)
abbrev kindOf (layer kind : String) : Menu.View := kindView layer "super" kind
/-- The weights of the rules' layer i + 1. -/
def Weights (layer : String) (i : ℕ) (w : String → Tensor.V) (x : Both) : Prop := ∀ q ∈ superWeights layer,
  Weighs (zone layer q.2.1) x ⟨.weight, 256 + (i + 1), q.1⟩ (q.2.2.1.map Readable.bare) (w q.1)
open KL.Super.Hybrid
/-- **State space blocks** write the middle stream, whose table is not among the parts L. -/
def Mixes (mix : List (Menu.View × Bool) → Act) (H : Known) (layer : String) (i : ℕ) (names : List Nm) (K : String → Masks) (L : List KL.Super.Hybrid.Part) : Prop :=
  ∀ w old into, Coded into.table (kindOf layer "state_space").tokens →
    Ends B into (fun x => H x ∧ Weights layer i w x ∧ Entered B (zone layer "state_space") (kindOf layer "state_space") old (after B i) x ∧
        Target B into (Nemotron.cell (256 + (i + 1)) "middle/stream") (Nemotron.cell (256 + (i + 1)) "middle/x") x)
      (mix [(kindOf layer "narrow", false), (kindOf layer "wide", true)] (kindOf layer "state_space") w old into) names (known K L) (tabsOf K L)
      (ofMiddle (i + 1) (·.step B)) (ofMiddle (i + 1) (·.marker B))
/-- **Attention or experts** write stream i + 1 with the cut S. -/
def Closes (kind : String) (S : KL.Super.Hybrid.Site) (act : Act) (H : Known) (layer : String) (i : ℕ) (names : List Nm) (K : String → Masks) (P : KL.Super.Hybrid.Part) : Prop :=
  ∀ w old into, Coded into.table tokens →
    Ends B into (fun x => H x ∧ Weights layer i w x ∧ Entered B (zone layer kind) (kindOf layer kind) old (middle B i) x ∧
        Target B into (Nemotron.cell (i + 1) "stream") (Nemotron.cell (i + 1) "stream/x") x)
      (act (kindOf layer kind) w old into) names (known K [P]) (tabsOf K [P]) (switch (i + 1) kind * S.step B) (switch (i + 1) kind * S.marker B)
end
variable {B Z m s}
theorem marks_sized {y : Atom.V} {A} [h : Z.Marks A] (b : Bordered y A) (G : (y : Tensor.V).Fair) : Z.Marks (Tensor.sized.V y false) := by
  have key v q : Bounds' (Tensor.sized.V y false) v q ↔ Bounds' A v q := G.bounds.trans ⟨fun k => b.bears.1 k.1, b.shares⟩
  have own a (m : a ∈ Tensor.sized.V y false) : ∃ u ∈ A, ({ u with masks := [] } : Axis) = { a with masks := [] } ∧ ∀ q, q ∈ a.masks ↔ q ∈ u.masks := by
    have n : (Readable.bare A).Nodup := b.1.2.1
    have n' : (Readable.bare (Tensor.sized.V y false)).Nodup := G.bare ▸ G.axes.1
    obtain ⟨u, i, e⟩ := List.mem_map.1 (show _ ∈ Readable.bare A from b.1.1 ▸ G.bare ▸ mem_bare m)
    refine ⟨u, i, e, fun q => ⟨fun k => ?_, fun k => ?_⟩⟩
    · obtain ⟨w, j, f, k⟩ := (key _ q).1 ⟨a, m, rfl, k⟩; exact List.inj_on_of_nodup_map n j i (f.trans e.symm) ▸ k
    · obtain ⟨w, j, f, k⟩ := (key _ q).2 ⟨u, i, rfl, k⟩; exact List.inj_on_of_nodup_map n' j m (f.trans e) ▸ k
  refine ⟨⟨⟨G.fitted, fun a m => ?_⟩, fun a m => ?_⟩, fun up a m j lt => ?_⟩ <;> obtain ⟨u, i, e, q⟩ := own a m <;>
    have s : u.size = a.size := congrArg (·.size) e
  · exact (congrArg (·.copy) e).symm.trans (h.sized.1.2 u i)
  · exact (h.sized.2 u i).imp (s ▸ ·) fun z => List.eq_nil_iff_forall_not_mem.2 fun k c => by simpa [z] using (q k).1 c
  · rw [← e, h.same up u i j (s ▸ lt)]; simp only [q]
theorem _root_.Readable.Direct.NamedOn.weighs {x n g A y} (h : NamedOn x n g A y) [Z.Marks A] (e : Readable.bare A = g.flatten) : Weighs Z x n g y :=
  ⟨⟨h.bounded.1.1.trans e, rfl⟩, fun _ _ s u => h.on s (Zone.lights fun _ m => .inl (u (e ▸ m))), h.off.dark fun _ m => .inl (e ▸ m), marks_sized h.bounded h.off.1⟩
theorem Weighs.inside {x n g a p q layer} (h : Weighs (zoneAt layer p) x n g a) (k : q → p) : Weighs (zoneAt layer q) x n g a :=
  ⟨h.axes, fun D ixs s u => (h.on D ixs s u).inside (zoneAt_inside k), h.dark.mono fun _ _ z => ⟨k z.1, z.2⟩, ⟨h.sized.1, fun up => h.sized.2 (k up)⟩⟩
theorem Entered.reads {r x Y} [h : Inner Z m] (k : Entered B Z m s r x) (u : ∀ D, Y.Inside Z D) : Reads B Y s r x :=
  ⟨⟨_, .inr ⟨m, rfl, congrArg (·.name) h.bare⟩, k.value.bounded, k.features.bounded⟩, k.value.on.1.inside (u _), k.features.on.1.inside (u _),
    k.step.1.1.inside (u _), k.step.2⟩
include S
theorem slot_only {u : Axis} (m : u ∈ tokens) (e : u.name = "slot") : u = slot := by
  simp only [tokens, S.position, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd e (by simp [card, span, cardAxis, axis, Model.pos])
theorem not_slot : ∀ w ∈ three :: channels, w.name ≠ "slot" := by rw [S.channels]; simp [channelTail, boundedOf, axis, three]
theorem Local.of [Inner Z m] {x D A f} {y u : Atom.V} [Z.Marks A] (h : Stores y (m.tokens ++ A) u) (e : Eqs Z x D u f) (s : Readable.bare A ⊆ D.axes) :
    Local Z m x D A y f := ⟨e.stores h (lights_tokens fun _ k => .inl (s k)), h.1, .stores h e.1⟩
theorem ByToken.here [Inner Z m] {a} (h : ByToken a) (G : a.Fair) : ByToken (Menu.View.here.V m a) := by
  have e := axes_here (Z := Z) (m := m) G fun v j => slot_only (h.1.1 j)
  refine ⟨⟨e ▸ h.1.1, fun v q k => ?_⟩, h.2.imp (by rintro rfl; rfl) (e ▸ ·)⟩
  unfold Menu.View.here.V at k e; split at k; · exact h.1.2 v q k
  rw [if_neg ‹_›] at e
  obtain ⟨w, j, rfl, c⟩ := (bears_named ((show Readable.bare _ = _ from e) ▸ G.axes)).1 k
  obtain ⟨u, i, rfl⟩ := List.mem_map.1 j
  split at c <;> rename_i z
  · rw [if_pos z]; exact Inner.bare Z
  · rw [if_neg z]; exact h.1.2 _ q (G.bears ⟨u, i, rfl, c⟩)
theorem Does.entered [Inner Z m] [Z.Marks channels] : Does (Hybrid.entered.V m s) fun s' l => l = [] ∧
    (∃ a b c, s' = { s with x := a, features := b, step := c }) ∧ ∀ r x, Reads B Z s r x → Entered B Z m s' r x :=
  .made (makes_own' (Z := Z)) fun a p => .made (makes_own' (Z := Z)) fun b q => .pure ⟨rfl, ⟨_, _, _, rfl⟩, fun r x ⟨⟨T, t, u, w⟩, e, f, g, k⟩ =>
    ⟨.of (p T _ u e.1 t fun v j => not_slot v (.tail _ j)) e (by simp [Dict.axes]), .of (q T _ w f.1 t (not_slot)) f (by simp [Dict.axes, show Readable.bare (three :: channels) = three :: Readable.bare channels from rfl]),
      .here g (fun _ v j c => (c.1 (k.1.2 v j c.2.1 ▸ rfl)).elim) fun v j => slot_only (k.1.1 j), k.here (Z := Z) g.1⟩⟩
end Readable.Direct.Super
