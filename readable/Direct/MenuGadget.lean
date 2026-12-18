-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rounding, division, roots and limits on a part of a table are those of KL.Super. -/
import Direct.MenuPart
import KL.SuperMambaRules
import KL.HybridSite
import KL.NemGadget
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec KL.Super Readable.Menu.Hybrid
open KL.Nemotron (Pieces roundRule rounded)
variable [Setting] [Booked] {K : Masks} {Z : Zone} {D : Dict} {p : Part.V} {c : Spec.Cell} {g : List Axes} {S : Berth K Z D p.grid c g}
  {H : Known} {a b : Tensor.V} {z z' : Spec.Ex} {x : Both} {n : Nm} {f k : ℕ}
open Lean.Parser.Tactic in
/-- The fields as runs of planes. -/
macro "laid_out " F:ident " [" l:simpLemma,* "]" : tactic => `(tactic| (
  have e := ($F).field; have w := ($F).width
  simp only [List.cons_append, $l,*, offset, List.map, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, String.reduceEq, if_true, if_false, true_or, or_true, add_zero, List.sum_cons, List.sum_nil,
    false_imp_iff, implies_true, and_true, or_false, false_or, ← add_assoc] at e w
  simp only [e]; clear e
  try simp (disch := omega) only [Tensor.top.V, from_run, slice_run, bits_run, plane_run, List.length_map, List.length_range]))
omit [Setting] [Booked] in
@[simp] theorem sums_ones : K.sums (Nemotron.ones c f k) = Nemotron.ones c f k := Masks.sums_form
omit [Setting] [Booked] in
theorem free_ones {v} : v ∈ (Nemotron.ones c f k).free ↔ 0 < k ∧ v ∈ varsOf c.ixs := by simp [Nemotron.ones, Free.form, pos_iff_ne_zero]
open Lean.Parser.Tactic in
macro "ruly" "[" l:simpLemma,* "]" : tactic => `(tactic| exact ⟨by loose, by frees [free_ones, $l,*]⟩)
open Lean.Parser.Tactic in
/-- The tensor's values, built from those of its parts, are the rule's. -/
macro "worth" "[" l:simpLemma,* "]" : tactic => `(tactic| (apply Zoned.congr; (· lit); intro _ _ _ _; simp [$l,*]; try ring_nf))
omit [Booked] in
theorem val_dressed {y : Atom.V} {θ φ brief reach} (h : Val y θ φ) (le : reach ≤ 92) : Val ({ y with brief, reach } : Atom.V) θ φ := by
  have e θ : Atom.V.val θ { y with brief, reach } = y.val θ := funext fun _ => atom_val_eq.trans (atom_val_eq (a := y)).symm
  obtain ⟨G, c⟩ := fair_atom.1 h.1; obtain ⟨F, G⟩ := Atom.V.good_iff.1 G
  refine ⟨fair_atom.2 ⟨Atom.V.good_iff.2 ⟨{ F with
    parts := by simp only [e]; exact F.parts, reads := by simpa only [e] using F.reads, kind := ?_, reach := le
    tagged := fun z => (F.tagged z).trans (by funext c; simp only [Atom.V.core, e]) }, G⟩, c⟩, fun η r => by rw [val_atom, e, ← h.2 η r, val_atom]⟩
  have := F.kind; dsimp only; generalize y.kind = k at *; cases k <;> first | exact this | exact ⟨this.1, this.2.1, fun w e => { this.2.2 w e with }⟩
omit [Booked] in
theorem Stores.reach {y : Atom.V} {A brief reach} (h : Stores y A a) (le : reach ≤ 92) : Stores { y with brief, reach } A a := ⟨h.1, fun θ φ k => val_dressed (h.2 θ φ k) le⟩
omit [Booked] in
theorem Berth.Named.brief {y : Atom.V} (h : S.Named x n y) : S.Named x n { y with brief := true } :=
  have v := val_dressed (brief := true) (.self (θ := x.θ) h.on.fair) (Atom.V.good_iff.1 (fair_atom.1 h.on.fair).1).1.reach
  S.name ⟨fun η i => (v.2 η i).trans (h.named.called η i), h.named.bounded, v.1, fun η i k => (v.2 η i).trans (h.named.off.2 η i k)⟩
omit [Booked] in
theorem _root_.Readable.Direct.SitsOn.ones {t} (s : SitsOn Z x D t c) (w : f + k ≤ t.table.width) :
    Zoned Z x D (added.V ((List.range k).map fun i => t.run (f + i) 1)) ((Nemotron.ones c f k).val x.W) :=
  (Zoned.added fun j m => .run s (by simp at m; omega)).congr fun _ _ _ _ => by simp [Nemotron.val_ones, sum_map_range]
omit [Booked] in
theorem form_axes {t} (h : FormOn t a) : a.axes ⊆ Grid.axes.V t := h.axes.1 ▸ List.Subset.refl _
theorem Tending.hold {name} (F : Fielded p [(name, k)] f) (pos : 0 < k) (h : Feeds S H a z) :
    Tending S H (Part.hold.V p name a) [] { zero := [c.number f k - z] } {} fun y _ => y = p.grid.run f k := by
  have := h.free; unfold Part.hold.V; laid_out F [add_zero]
  refine .first (.rule rfl _ (by ruly [add_zero]) fun x u k => ?_) (.pure fun _ _ _ => rfl)
  have := h.on x u k; obtain ⟨-, s⟩ := u; exact ⟨by worth [], by wears⟩
theorem Tending.round {total cut} (F : Fielded p [("value", total + 1)] f) (le : 0 < cut ∧ cut ≤ total) (h : Feeds S H a z) :
    Tending S H (round.V p total cut a) [] { zero := [roundRule c f total cut z] } {}
      fun y x => Zoned Z x D y ((rounded c f total cut).val x.W) ∧ FormOn p.grid y := by
  obtain ⟨j, rfl⟩ : ∃ j, cut = j + 1 := ⟨cut - 1, by omega⟩
  have w := F.width; simp at w
  refine ((Tending.hold (z := z + .num (2 ^ total + 2 ^ (j + 1) / 2)) F (by omega) ⟨by simpa [Free.add, Free.number'] using h.free, fun x u k => ?_⟩).bind fun y => .pure ?_).same .rfl .rfl .rfl
  · have := h.on x u k; worth [pow_succ]
  · rintro x ⟨-, s⟩ ⟨-, rfl⟩; rw [from_run w]; exact ⟨by worth [rounded], by form_on⟩
/-- z is a + plus. -/
theorem Tending.shift' {name bits plus} (n) (F : Fielded p [("rest", k)] f) (le : 0 < k ∧ bits ≤ min 88 (126 - k)) (o : K.stored n) (h : Feeds S H (a + plus) z)
    (G : ∀ x, S.Has x → H x → ∃ φ ψ, Zoned Z x D a φ ∧ Zoned Z x D plus ψ) :
    Tending S H (shift.V p name a bits plus) [n] { zero := [shifted c f k (.leaf n c.ixs) z], within := [whole n c.ixs (min 88 (126 - k))] }
      { within := [(n, c.ixs, -2 ^ bits, 2 ^ bits)] } fun y x => S.Named x n y := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := h.free; unfold shift.V; laid_out F [add_zero]
  refine (Does.storedOn n g S.fair.masks).bind ?_
  rintro y _ ⟨rfl, st⟩
  refine Does.one .whole fun _ _ => .pure ?_
  generalize hb : min 88 (126 - (j + 1)) = r at *
  have st' := Stores.reach (brief := y.brief) (reach := r) st (by omega)
  have b : Atom.V.bound { y with reach := r } = r := if_neg (show r ≠ 92 by omega)
  let A := z + (.num (2 ^ (j + 1) / 2) - c.number f (j + 1))
  have fr : A.free ⊆ varsOf c.ixs := by frees [A]
  have val x (u : S.Has x) (k : H x) : Eqs Z x D (a + (plus + 2 ^ j - p.grid.run f (j + 1))) ((K.sums A).val x.W) := by
    obtain ⟨φ, ψ, p, q⟩ := G x u k; have i := h.on x u k; obtain ⟨-, s⟩ := u
    have := p.add ((q.add ((Zoned.ofNat (k := 2)).pow (k := j))).sub (.run (first := f) (k := j + 1) s (by omega)))
    refine ⟨this.fair, fun η e m o => (this.1.2 η e m o).trans ?_⟩
    have := ((p.add q).1.2 η e m o).symm.trans (i.1.2 η e m o)
    simp [A, pow_succ] at this ⊢; rw [← this]; ring
  have one : Tends S H [.kept y n g] [n] { zero := [shifted c f (j + 1) (.leaf n c.ixs) z] } {} (S.Named · n y) :=
    .kept (fun _ => .keptDiv S.valid S.spells st (S.sized ▸ S.covers) (fun x k => ⟨S.spans, val x k.1 k.2, k.1.1.defined' S.valid o S.exact fr⟩) (.nil fun _ => And.right))
      (List.append_subset.2 ⟨fun _ => id, fr⟩)
  have more x (u : S.Has x) (k : H x) (m : S.Named x n y) : S.Named x n { y with reach := r } := by
    have q := (val x u k).1.div (k := j + 1); have e η (i : InRange η) := ((st'.2 x.θ _ (.self q)).2 η i).trans ((st.2 x.θ _ (.self q)).2 η i).symm
    exact S.name ⟨fun η i => (e η i).trans (m.named.called η i), st'.1, .stores st' q⟩
  refine one.append (l' := [_]) (names' := []) (R' := { within := [_] }) (P' := { within := [_] }) ⟨fun tabs => (Tells.wholeOn S.valid S.spells (by omega)
    (fun x k => (more x k.1 k.2.1 k.2.2).named) (fun η i => (alive_many fun v m => ?_).1 i) (.nil (post := fun _ => True) fun _ _ => trivial)).1.mono (fun _ => id) .rfl (fun _ _ => by simp [known_iff, b, whole]) fun _ => id,
    fun x u k _ => more x u k.1 k.2, fun _ x u k _ η e m i w => ⟨nofun, nofun, List.forall_mem_singleton.2 ?_⟩, List.forall_mem_singleton.2 trivial, nofun⟩
  · cases e : v.masks with
    | nil => exact .inr rfl
    | cons q _ => exact .inl (S.fair.placed v m q (by simp [e])).1
  · have := ((more x u k.1 k.2).on.1.small_at m i (by rw [b]; split <;> omega)).1 (w _ (.head _) rfl)
    rw [b] at this; have : (2 : ℤ) ^ (if x.honest then bits else r) ≤ 2 ^ r := pow_le_pow_right₀ one_le_two (by split <;> omega)
    simp only [whole]; omega
theorem Tending.shift {name bits} (n) (F : Fielded p [("rest", k)] f) (le : 0 < k ∧ bits ≤ min 88 (126 - k)) (o : K.stored n) (h : Feeds S H a z) :
    Tending S H (shift.V p name a bits 0) [n] { zero := [shifted c f k (.leaf n c.ixs) z], within := [whole n c.ixs (min 88 (126 - k))] }
      { within := [(n, c.ixs, -2 ^ bits, 2 ^ bits)] } fun y x => S.Named x n y := by
  exact .shift' n F le o ⟨h.free, fun x u k => ((h.on x u k).add (.ofNat (k := 0))).congr fun _ _ _ _ => by simp⟩ fun x u k => ⟨_, _, h.on x u k, .ofNat⟩
theorem Tending.divide {q r} (F : Fielded p (divideFields q r) f) (pos : 0 < r) (u : p.grid.table.hashed = true) (h : Feeds S H a z) (h' : Feeds S H b z') :
    Tending S H (divide.V p a b) [] { zero := Nemotron.divide c f q r z z' } {} fun y _ => y = p.grid.run f q := by
  have := h.free; have := h'.free; unfold divide.V; simp only [u, if_true]; laid_out F [divideFields]
  refine .first (.rule rfl _ (by ruly [add_zero]) fun x u k => ?_) (.first (.rule rfl _ (by ruly [add_zero]) fun x u k => ?_) (.pure fun _ _ _ => rfl))
  all_goals have := h.on x u k; have := h'.on x u k; obtain ⟨-, s⟩ := u; exact ⟨by worth [], by wears⟩
/-- In a prescribed table. -/
theorem Tending.divide' {q r} (F : Fielded p (divideFields q r) f) (pos : 0 < r) (u : p.grid.table.hashed = false) (h : Feeds S H a z) (h' : Feeds S H b z') :
    Tending S H (divide.V p a b) [] { zero := [c.number (f + q) r + c.number (f + q + r) r + 1 - z', c.number f q * z' + c.number (f + q) r - z] } {}
      fun y _ => y = p.grid.run f q := by
  have := h.free; have := h'.free; unfold divide.V; simp only [u, Bool.false_eq_true, if_false]; laid_out F [divideFields]
  refine .first (.rule rfl _ (by ruly [add_zero]) fun x u k => ?_) (.first (.rule rfl _ (by ruly [add_zero]) fun x u k => ?_) (.pure fun _ _ _ => rfl))
  all_goals have := h.on x u k; have := h'.on x u k; obtain ⟨-, s⟩ := u; exact ⟨by worth [], by wears⟩
theorem Tending.root {bits cut} (F : Fielded p (rootFields bits cut) 0) (h : Feeds S H a z) :
    Tending S H (root.V p cut a) [] { zero := rootRules c bits cut z } {} fun y _ => y = p.grid.run 0 bits + 1 := by
  have := h.free; unfold root.V; laid_out F [rootFields, zero_add]
  refine .first (.rule rfl _ (by ruly [add_zero]) fun x u k => ?_) (.first (.rule rfl _ (by ruly [add_zero]) fun x u k => ?_) (.pure fun _ _ _ => rfl))
  all_goals have := h.on x u k; obtain ⟨-, s⟩ := u; refine ⟨by worth [show 2 * cut + bits + 1 - 2 * cut = bits + 1 by omega], by wears⟩
/-- The rules of Hybrid.Site.root. -/
def stepRules (C : KL.Super.Cut) (t : Spec.Cell) (grain squares : Spec.Ex) : List Spec.Ex := let f : ℕ := C.cap + 1 + C.top
  [grain * (C.full t * C.full t) - 1 - t.number f C.room - squares,
    t.number f C.room + t.number (f + C.room) C.room + 1 - grain * (2 * C.full t - 1), Nemotron.ones t (C.cap + 1) C.top * (.num (C.cap + 1) - Nemotron.ones t 0 (C.cap + 1))]
omit [Setting] [Booked] in
theorem clog_eq (h : 0 < k) : Nat.clog 2 k = (k - 1).size :=
  le_antisymm ((Nat.clog_le_iff_le_pow one_lt_two).2 (by have := Nat.lt_size_self (k - 1); omega))
    (Nat.size_le.2 (by have := Nat.le_pow_clog one_lt_two k; omega))
theorem Tending.stepped {C : KL.Super.Cut} (F : Fielded p (stepFields C) 0) (pos : 0 < C.top ∧ 0 < C.grain) (h : Feeds S H (C.grain * a) z) (h' : Feeds S H b z') : Tending S H (step.V p C a b) [] { zero := stepRules C c z z' } {}
      fun y x => Zoned Z x D y ((C.full c).val x.W) ∧ FormOn p.grid y := by
  have := h.free; have := h'.free; have r : C.top + 14 + (C.grain - 1).size = C.room := by rw [KL.Super.Cut.room, clog_eq pos.2]
  have : 14 ≤ C.room := by omega
  unfold step.V; laid_out F [stepFields, zero_add, r]
  refine .perm (List.perm_append_comm (l₁ := [_]) (l₂ := [_, _])) (.first (.product _ (by ruly [add_zero]) fun x u k => ?_) (.first (.rule rfl _ (by ruly [KL.Super.Cut.full]) fun x u k => ?_) (.first (.rule rfl _ (by ruly [KL.Super.Cut.full]) fun x u k => ?_)
    (.pure fun x u _ => ?_))))
  · rw [List.map_map]
    exact ⟨_, _, u.2.ones (by omega), .added fun j m => Zoned.ofNat.sub (.run u.2 (by simp at m; omega)), fun _ => by simp [sum_map_range]⟩
  iterate 2 have := h.on x u k; have := h'.on x u k; obtain ⟨-, s⟩ := u; refine ⟨by worth [KL.Super.Cut.full], by wears⟩
  obtain ⟨-, s⟩ := u; exact ⟨by worth [KL.Super.Cut.full], by form_on⟩
theorem Tending.box {X : Box} (F : Fielded p (boxFields X) f) (pos : 1 < X.held ∧ 0 < X.excess) :
    Tending S H (box.V p X) [] { zero := [boxRule c f X.held X.excess] } {}
      fun y x => Zoned Z x D y ((.num (2 ^ X.low) * taken c f X.held X.excess : Spec.Ex).val x.W) ∧ FormOn p.grid y := by
  obtain ⟨low, held, excess, middle⟩ := X; dsimp only at pos ⊢
  obtain ⟨j, rfl⟩ : ∃ j, held = j + 1 := ⟨held - 1, by omega⟩
  have drop (f : ℕ → Tensor.V) : ((List.range (j + 1)).map f).dropLast = (List.range j).map f := by simp [List.range_succ]
  unfold box.V; laid_out F [boxFields]
  simp only [drop, List.map_map, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  refine .first (.product _ (by ruly [boxRule]) fun x ⟨_, s⟩ k => ?_) (.pure fun x ⟨_, s⟩ _ => ⟨by worth [taken], by form_on⟩)
  have up : Zoned Z x D _ _ := .run (first := f + j) (k := 1) s (by omega)
  exact ⟨_, _, .added fun i m => ((Zoned.run s (by simp at m; omega)).add up).sub .ofNat, .added fun i m => up.sub (.run s (by simp at m; omega)),
    fun e => by simp [boxRule, sum_map_range, Finset.sum_add_distrib, add_assoc]; ring_nf; simp⟩
theorem Tending.clamp {total cut bits} (F : Fielded p (clampFields total cut bits) f) (pos : 0 < cut ∧ 0 < bits ∧ cut + bits ≤ total) (h : Feeds S H a z) :
    Tending S H (clamp.V p cut a) [] { zero := clampRules c f cut bits (total + 1 - cut - bits) z } {}
      fun y x => Zoned Z x D y ((clamped c f cut bits).val x.W) ∧ FormOn p.grid y := by
  obtain ⟨j, rfl⟩ : ∃ j, cut = j + 1 := ⟨cut - 1, by omega⟩
  have := h.free; generalize e : total + 1 - (j + 1) - bits = far; have : 0 < far := by omega
  rw [clampFields, e] at F
  have G : Fielded p (boxFields ⟨0, 2, far, 2⟩) (f + (j + 1 + bits - 1)) :=
    (Fielded.right (fields := [("low", j + 1 + bits - 1)]) (sub := [("top", 2), ("excess", far)]) F (by simp)).at (by simp)
  unfold clamp.V; laid_out F [add_zero]
  refine .perm (.swap ..) ((Tending.box G ⟨one_lt_two, this⟩).bind (names' := []) (R' := { zero := [_] }) (P' := {}) fun y => .first (.rule rfl _ ?_ ?_) (.pure ?_))
  · ruly [taken]
  · rintro x u ⟨k, _, _⟩; have := h.on x u k; obtain ⟨-, s⟩ := u; exact ⟨by worth [taken, pow_succ], by wears⟩
  · rintro x ⟨_, s⟩ -; rw [show j + 1 + bits - 1 - (j + 1) = bits - 1 by omega]; exact ⟨by worth [clamped], by form_on⟩
theorem Tending.rectifier (F : Fielded p rectifierFields 0) (h : Feeds S H a z) :
    Tending S H (rectifier.V p a) [] { zero := KL.Super.rectifier c 13 6 10 true z } {}
      fun y x => Zoned Z x D y ((rectified c 13 6).val x.W) ∧ Across x p.grid y := by
  have := h.free; unfold rectifier.V; laid_out F [rectifierFields, zero_add, Nat.reduceAdd]
  refine .perm (List.reverse_perm [_, _, _]) (.first (.product _ (by ruly [add_zero]) fun x ⟨_, s⟩ k => ?_) (.first (.product _ (by ruly [add_zero]) fun x ⟨_, s⟩ k => ?_) (.first (.rule rfl _ (by ruly [add_zero]) fun x u k => ?_)
    (.pure fun x ⟨_, s⟩ _ => ⟨by worth [rectified], (Across.form .run (.run S.fair)).mul (by fair) (form_axes (by form_on))⟩))))
  · exact ⟨_, _, .run s (by omega), Zoned.ofNat.sub (s.ones (by omega)), by simp⟩
  · exact ⟨_, _, (s.ones (by omega)).sub (Zoned.ofNat.mul (.run s (by omega))), s.ones (by omega), by simp⟩
  · have := h.on x u k; obtain ⟨-, s⟩ := u; exact ⟨by worth [], by wears⟩
theorem Tending.mirror (n) (F : Fielded p mirrorFields 0) (o : K.stored n) (h : Feeds S H a z) :
    Tending S H (mirror.V p a) [n] { zero := KL.Super.mirror c (.leaf n c.ixs) z } {}
      fun y x => Zoned Z x D y ((mirrored c (.leaf n c.ixs)).val x.W) ∧ Across x p.grid y ∧ y.terms.length = 1 := by
  have := h.free; unfold mirror.V; laid_out F [mirrorFields, zero_add]
  refine (Does.storedOn n g S.fair.masks).bind ?_
  rintro y _ ⟨rfl, st⟩
  let A := z + .num (2 ^ 11 + 2 ^ 6) + (.num (2 ^ 12) * c.number 12 8 - c.number 0 12)
  have fr : A.free ⊆ varsOf c.ixs := by frees [A]
  have one : Tends S H [.kept y n g] [n] { zero := [.num (2 ^ 13) * .leaf n c.ixs - A] } {} (S.Named · n y) :=
    .kept (fun _ => .keptDiv S.valid S.spells st (S.sized ▸ S.covers) (fun x k => ⟨S.spans, And.left (by have := h.on x k.1 k.2; have := k.1.2; worth [A]),
      k.1.1.defined' S.valid o S.exact fr⟩) (.nil fun _ => And.right)) (List.append_subset.2 ⟨fun _ => id, fr⟩)
  refine Does.mono (Q := fun r l => Tends S (fun x => H x ∧ S.Named x n y) l ([] ++ []) ({} ++ { zero := [.leaf n c.ixs * (c.number 12 8 - .leaf n c.ixs)] }) ({} ++ {}) _) ?_
    fun _ _ => one.append
  refine Tending.bind (.spare rfl (fun x => (c.number 12 8 - .leaf n c.ixs : Spec.Ex).val x.W) ?_) fun u => .first (.rule rfl _ (by ruly [add_zero]) ?_)
    ((Tending.spare rfl (fun x => (16 * .leaf n c.ixs + (c.number 7 5 - 16) : Spec.Ex).val x.W) ?_).bind (names' := []) (R' := {}) (P' := {}) fun v => .pure ?_)
  · rintro x ⟨_, s⟩ ⟨_, _, _⟩; exact And.left (by worth [])
  · rintro x - ⟨⟨_, _, _⟩, _, _, _⟩; exact ⟨by worth [], by wears⟩
  · rintro x ⟨_, s⟩ ⟨⟨_, _, _⟩, _⟩; exact And.left (by worth [])
  · rintro x - ⟨⟨⟨_, k⟩, _⟩, k'⟩
    exact ⟨(k.on.mul k'.on).congr (by simp [KL.Super.mirrored]), k.local.across.mul k'.on.fair fun u => (k'.across.axes u).1, single_mul rfl rfl⟩
end Readable.Direct.Super
