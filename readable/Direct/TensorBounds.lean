-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Words, masks as numbers, and ones. -/
import Direct.TensorAlgebra
import Direct.Sane
noncomputable section
namespace Readable
open Direct
variable [Setting] {θ : Tabs F} {A : Axes} {v : Axis} {x : Atom.V} {f : Place → F} {name : String} {n : ℕ}
theorem showsOn_ones (b : Sized [v]) (p : 0 < v.size) (o : name ≠ "masks") (w : name ≠ "ones" ∨ 1 < v.size) : ShowsOn (ones.V v name) [v] fun _ => 1 :=
  showsOn_known (e := 1) (good_ones p (b.1 v (.head _))) b (by have := b.2 v (.head _); cases v; cases this; rfl) rfl rfl o
    (w.imp_right fun h => List.forall_mem_singleton.2 (.inl h))
theorem makes_mask {masks} (c : v.copy = 0) (h : ∀ m ∈ masks, m.Fits v.size) : Makes (maskOn.V masks v) fun y =>
    (v.masks = [] → y.reads = [] ∧ Shows y [v] fun η => ind (∀ m ∈ masks, m.On (η v))) ∧ (v.masks ≠ [] → ShowsOn y [{ v with masks }] fun _ => 1) := by
  refine (makes_numbered (a := ones.V { v with masks } _) fun id tag t k _ p => Atom.V.good_iff.2 ⟨{ (good_ones (v := { v with masks }) (name := "") (p _ (.head _) :) h).fine with
    parts := (absurd rfl ·), reads := fun _ _ _ => funext fun _ => by simp only [atom_val_eq, ones.V, Atom.laid.V, Kind.V.val]
    tagged := fun _ => k.trans (funext₂ fun _ _ => by simp only [Atom.V.core, atom_val_eq, ones.V, Atom.laid.V]), untagged := (absurd · t) }, nofun, nofun⟩).mono ?_
  rintro _ ⟨G, id, tag, rfl⟩; obtain ⟨_, _, _, _, _⟩ := v; cases c
  refine ⟨?_, fun e => showsOn_known (e := 1) G ⟨List.forall_mem_singleton.2 h, by simp⟩ rfl rfl rfl ?_ (.inl ?_)⟩
  · rintro ⟨⟩
    exact ⟨rfl, rfl, fun θ => ⟨good_atom.2 ⟨G, List.forall_mem_singleton.2 rfl, .inl ⟨rfl, _, rfl⟩⟩, fun η _ => by
      simp [val_single, atom_val_eq, ones.V, Atom.laid.V, Kind.V.val, Kind.V.Whole, Opened, masked, bare]⟩⟩
  all_goals simp [ones.V, Atom.laid.V, e]
theorem showsOn_told (b : Sized A) : Makes (told.V name A) fun y => InFile name (volume A) ∧ ShowsOn y A fun η => wordOf name (index (bare A) η) := by
  refine .bind makes_firstWord ?_; rintro _ ⟨rfl, -⟩
  refine .bind .require fun _ lt => .bind makes_word fun w ⟨named, _, e⟩ =>
    (makes_sized b.1).bind fun y ⟨G, a, k, r, p, s, o, _⟩ => .pure ⟨named, ?_⟩
  obtain ⟨F, G⟩ := Atom.V.good_iff.1 G; replace lt := of_decide_eq_true lt
  have pos : 0 < volume A := volume_bare ▸ List.prod_pos (List.forall_mem_map.2 fun v m => (F.axes v (a ▸ m)).1)
  have u : let id := 2 ^ 59 + firstOf name; id ≠ 0 ∧ ("public" = "ones" ↔ id = 2 ^ 61) ∧ ("public" = "ones" → (bare A).length = 1) ∧
      (fun is => w [flat.V A is]) = fixedEntry id (bare A) := ⟨by omega, by simp; omega, by simp, funext fun is => by
    simp only [fixedEntry, e pos, flat_unmasked, volume_bare, Nat.add_sub_cancel_left, if_pos (show 2 ^ 59 + firstOf name < 2 ^ 60 by omega), wordOf]⟩
  refine ShowsOn.of (showsOn_known (e := fun is => w [flat.V A is]) (by refine Atom.V.good_iff.2 ⟨{ F with
    parts := (absurd p ·), reads := fun _ _ _ => funext fun _ => by simp only [atom_val_eq, k, Kind.V.val]
    kind := by simp [*], tagged := (absurd rfl ·), untagged := fun _ => ?_ }, G⟩; simpa only [k, o, a] using u) b (by exact s) (by exact k)
    (by exact r) (by simp [o]) (.inl (by simp [o]))) fun q η i => ?_
  rw [e pos, ← flat_unmasked, flat_map', if_pos (volume_bare ▸ index_lt i q.volume_pos)]
/-- The axes, with those of the same names in their stead. -/
def replaced (A B : Axes) : Axes := A.map fun v => (B.find? (·.name = v.name)).getD v
theorem Fitted.replaced {B} (h : Fitted A) (g : Fitted B) : Fitted (replaced A B) := List.forall_mem_map.2 fun v m => by
  cases e : B.find? (·.name = v.name); exacts [h v m, g _ (List.mem_of_find?_eq_some e)]
theorem gives_localTo (h : Fitted (Atom.sized.V x)) (u : Fitted A) : let L := replaced (Atom.sized.V x) A
    Gives (Atom.localTo.V x A) n fun y n' => Bordered y L ∧ (∀ i ∈ y.reads, i < n') ∧ ∀ θ f, Val x θ f → Val y θ fun η => ind (Alive (many L) η) * f η :=
  (gives_stored' (h.replaced u)).mono fun _ _ _ k => ⟨k.1, k.2.1, k.2.2.2⟩
end Readable
