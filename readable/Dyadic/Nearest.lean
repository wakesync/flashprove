-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rounded sums. -/
import Dyadic.Sites
import Dyadic.Twins.Ends
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Bfloat Bfloat
variable [Setting] [Booked] {D : Dict} {g : List Axes} {A : Axes} {y : Site.V} {s : Bf16.Site} {H : Known} {hashed : Bool}
omit [Booked] in
theorem Has.carried {x : Atom.V} {θ f} (h : Has x θ f) : Has ({ x with carried := true } : Atom.V) θ f := by
  have e θ : Atom.V.val θ { x with carried := true } = x.val θ := funext fun _ => atom_val_eq.trans (atom_val_eq (a := x)).symm
  obtain ⟨G, c⟩ := good_atom.1 h.1; obtain ⟨F, G⟩ := Atom.V.good_iff.1 G
  exact ⟨good_atom.2 ⟨Atom.V.good_iff.2 ⟨{ F with
    parts := by simpa only [e] using F.parts, reads := by simpa only [e] using F.reads
    tagged := fun z => (F.tagged z).trans (by funext c; simp only [Atom.V.core, e]) }, G⟩, c⟩,
    fun η r => by rw [val_atom, e, ← h.2 η r, val_atom]⟩
theorem Yields.nearest' (h : Sited D g A hashed s y) (store : s.entry.shape = .store) {S} (z : Spec.Dy) (point : z.point ≤
    s.entry.point)
    (k : ∀ x, H x → Spread x s.table.table g y.table ∧ Equals x D S (z.val x.W)) :
    Yields H (Site.nearest.V y S) (fun a => a.axes.Perm A ∧ ∀ θ, Has a θ ((y.value : Tensor.V).val θ)) (s.roles.map s.name)
      (Summed hashed s z) fun a x => Titled x (s.name "value") g 133 a ∧ x.Lodges y := by
  have v : "value" ∈ s.roles := by simp [Bf16.Site.roles, store]
  have p : s.entry.cell.valuePoint = 133 := by rw [Bf16.Entry.cell, store]; rfl
  have m : s.entry ∈ Bf16.allEntries := List.mem_append_left _ h.entry
  refine .mono (.bind (names' := []) (R' := fun x => (x.honest → ∀ e, Ok e → |s.entry.value (s.bits x.W e)| ≤ 2 ^ 128) ∧ True)
    (.equals' h z point none nofun fun x a => ⟨(k x a).1, (k x a).2, .none⟩) (fun _ => id) fun _ _ => 
    .made (makes_stored h.good.axes.2.1) fun a ⟨⟨e, _⟩, ⟨_, kind, _⟩, u⟩ => ?_) (by simp)
    fun x _ => ⟨fun w => w.1.1, fun w => ⟨⟨w, nofun⟩, fun i e o => (w.2 i e o).2.1 store, trivial⟩⟩
  replace u θ := (u θ _ (.self h.laid.value.1)).carried
  refine fun _ _ _ c _ => .pure ⟨[.named _], ⟨.cons le_rfl ⟨trivial, rfl⟩ (.nil le_rfl), .cons' ⟨rfl, rfl, rfl, rfl⟩ (.nil
      ⟨rfl, rfl, rfl, rfl⟩), c⟩, ⟨e ▸ h.axes, u⟩,
    by simp [Event.Inside], .cons (v := .named _) trivial (fun _ _ => ⟨(u 0).1, rfl, _, kind⟩) (fun x w _ => (and_iff_right
        trivial).trans ?_) (fun _ w _ _ => w)
      (.nil fun x w => ⟨⟨(u 0).1, fun η r => (congrArg _ ((u _).2 η r)).trans (p ▸ (w.2.1.1 v).2 η r)⟩, w.2.2⟩)⟩
  refine (h.valid.forall_iff (Q := fun e => x.honest → |s.entry.value (s.bits x.W e)| ≤ 2 ^ 128) fun η e i => imp_congr_right
      fun _ => ?_).trans
    ⟨fun w i e o => w e o i, fun w e o i => w i e o⟩
  obtain ⟨W, al⟩ := h.alike (k x w.1).1 i
  rw [Tensor.V.rat, (u _).2 η i.range, ← (Bf16.Entry.values_congr m al).2.2.1, show Dya.rat _ = _ from h.laid.value.2.2.2 _ η
      i.range W, h.same.1]
  have := s.entry.part_grid (Bf16.all_fine _ m).1 ⟨0, (zero_div _).symm⟩ (y.bits x.θ η) "value"
  simp [Slight, store, Bf16.Entry.part, List.lookup, p] at this ⊢; simp [this]
theorem Yields.nearest (h : Sited D g A hashed s y) (store : s.entry.shape = .store) {S} (z : Spec.Dy) (point : z.point ≤
    s.entry.point)
    (k : ∀ x, H x → Spread x s.table.table g y.table ∧ Equals x D S (z.val x.W)) :
    Yields H (Site.nearest.V y S) (·.axes.Perm A) (s.roles.map s.name) (Summed hashed s z) fun a x => Titled x (s.name "value")
        g 133 a :=
  Declares.mono (nearest' h store z point k) fun _ _ => .imp And.left (.imp_right (.imp_right fun u x m => (u x m).1))
end Readable.Direct.Dy
