-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sites whose values are whole numbers, or are stored from a floor on. -/
import Dyadic.Nearest
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Finset Function Readable.Bfloat Bfloat
variable [Setting] [Booked] {D : Dict} {g : List Axes} {A : Axes} {y : Site.V} {s : Bf16.Site} {H : Known} {hashed : Bool}
theorem Yields.wholly (h : Sited D g A hashed s y) (whole : s.entry.shape = .whole) {S mask} (z : Spec.Dy) (point : z.point ≤ s.entry.point) (w : Option Spec.Dy)
    (decay : w.isSome → s.entry.shape = .decay) (k : ∀ x, H x → Spread x s.table.table g y.table ∧ Equals x D S (z.val x.W) ∧
      Option.Rel (fun a (u : Spec.Dy) => Equals x D a (u.val x.W)) mask w) :
    Yields H (Site.equals.V y S mask) (fun _ => True) (s.roles.map s.name)
      (fun x => Summed hashed s z x ∧ ∀ u ∈ w, x.Nil (s.part "masked" - u)) fun _ x =>
      (("size" ∈ s.roles → Titled x (s.name "size") g 0 y.value) ∧
      ("highest" ∈ s.roles → Titled x (s.name "highest") g 0 y.highest)) ∧ x.Lodges y := by
  have m : s.entry ∈ Bf16.allEntries := List.mem_append_left _ h.entry
  refine .made (makes_summing h.laid (h.same.1 ▸ m)) ?_
  rintro _ ⟨ψ, rfl, G⟩
  replace G x (a : H x) := G (k x a).2.1.1 mask (by
      obtain _ | _ := (k x a).2.2; exacts [by rintro _ ⟨⟩; exact ‹Equals ..›.1, nofun])
  let φ role θ η := (s.entry.part (y.bits θ η) (S.rat θ fun v => if v ∈ Grid.axes.V y.table then η v else 0) role).2
  have val x (a : H x) η e (i : Match D η e) role : φ role x.θ η = (s.entry.part (s.bits x.W e) (z.val x.W e) role).2 := by
    rw [← (k x a).2.1.dy i, ← s.entry.part_congr m (h.alike (k x a).1 i).2]
    refine congrArg (fun q => (s.entry.part _ (Dya.rat q) role).2) (val_congr fun v u => ite_eq_left_iff.2 fun c => ?_)
    have o := not_not.1 (mt ((G x a).S.2 v u) c); have := i.range v (by omega); omega
  have long x (a : H x) role : Long x (s.name role) g (s.entry.part 0 0 role).1 (φ role) ↔
      ∀ e, Ok e → (s.part role (s.entry.part 0 0 role).1).val x.W e = (s.entry.part (s.bits x.W e) (z.val x.W e) role).2 :=
    h.valid.forall_iff fun η e i => by rw [val x a η e i, Bf16.Site.part, Dy.val_leaf, h.spells η e i, eq_comm]
  have read x (a : H x) {b f} (u : y.Reads b f) role (o : ∀ b S, f b = (s.entry.part b S role).2) η (i : InRange η) : b.rat x.θ
      η = φ role x.θ η :=
    let ⟨e, j⟩ := h.valid.env i; (u.2.2.2 _ η i (h.alike (k x a).1 j).1).trans (o ..)
  refine .mono (.longs s.roles φ s.name (s.entry.part 0 0 · |>.1) h.covers h.good.axes (fun _ => rfl) (fun role _ θ η ξ e =>
      ?_) (fun x a role _ η i => ?_)
    (names := []) (R := fun x => (x.Sized (s.psi, 32) ∧ (∀ u ∈ w, x.Nil (s.part "masked" - u)) ∧
      (x.honest → ∀ e, Ok e → s.entry.Firm hashed (s.bits x.W e) (z.val x.W e))) ∧ True)
    fun _ _ _ c _ => .pure ⟨[.site _], ⟨.cons le_rfl ⟨trivial, rfl⟩ (.nil le_rfl), .cons' ⟨rfl, rfl, rfl, rfl⟩ (.nil ⟨rfl, rfl,
        rfl, rfl⟩), c⟩, trivial,
      by simp [Event.Inside], .cons (v := .site _) trivial (fun x a => ⟨G x a.1, h.good, h.same.1 ▸ h.entry⟩) (fun x a _ =>
          (and_iff_right trivial).trans ?_) (fun _ a b _ => And.intro a b)
        (.nil fun x ⟨a, b⟩ => ⟨
          ⟨fun u => ⟨h.laid.value.1, fun η i => .trans ?_ (a.2 _ u η i)⟩, fun u => ⟨h.laid.highest.1, fun η i =>
            .trans ?_ (a.2 _ u η i)⟩⟩, _, _, _, b⟩)
        fun x a η i => ?_⟩) (by simp) fun x a => ?_
  · exact congrArg₂ (fun b q => (s.entry.part b (S.rat θ q) role).2) (funext fun k => by rw [Site.V.bits, at_congr e rfl]; rfl)
      (funext fun v => ite_congr rfl (e v) fun _ => rfl)
  · obtain ⟨e, j⟩ := h.valid.env i
    rw [val x a η e j, Bf16.Entry.part_point]; exact s.entry.part_grid (Bf16.all_fine _ m).1 (grid_of_point point ..) ..
  · refine (h.valid.forall_iff (Q := fun e => |s.psi.val x.W e| ≤ (32 : ℕ) ∧ (∀ u ∈ w, (s.part "masked" - u).val x.W e = 0) ∧
      (x.honest → s.entry.Firm hashed (s.bits x.W e) (z.val x.W e))) fun η e i => ?_).trans
      ⟨fun u => ⟨(u · · |>.1), fun q j e o => (u e o).2.1 q j, fun j e o => (u e o).2.2 j⟩, fun u e o => ⟨u.1 e o, (u.2.1 · · e
          o), (u.2.2 · e o)⟩⟩
    obtain ⟨W, al⟩ := h.alike (k x a.1).1 i; have total := (k x a.1).2.1.dy i
    refine and_congr ?_ (and_congr ?_ (imp_congr_right fun _ => ?_))
    · rw [(G x a.1).psi.2.2 _ η i.range W, show s.psi.val x.W e = _ - 1 / 2 from (long x a.1 "psi").1 (a.2 _ (by
          simp [Bf16.Site.roles])) e i.ok,
        ← (Bf16.Entry.values_congr m al).2.1, ← total, ← h.same.1]; rfl
    · obtain @⟨b, u, j⟩ | _ := (k x a.1).2.2; swap; · simp [Site.V.Masked]
      have := (long x a.1 "masked").1 (a.2 _ (by simp [Bf16.Site.roles, decay rfl])) e i.ok
      rw [← val x a.1 η e i, ← read x a.1 h.laid.masked _ (fun _ _ => h.same.1 ▸ rfl) η i.range] at this
      simp only [Site.V.Masked, Option.mem_def, Option.some.injEq, forall_eq', Dy.val_sub, sub_eq_zero, ← j.dy i]
      exact Dya.rat_inj.eq_iff.symm.trans (Eq.congr_left this.symm)
    · rw [← firm_congr m al, ← total, ← h.same.1, ← h.same.2.2.2]; rfl
  · exact read x a.1 h.laid.value _ (fun _ _ => h.same.1 ▸ if_pos (h.same.1 ▸ whole :)) η i
  · exact read x a.1 h.laid.highest _ (fun _ _ => h.same.1 ▸ rfl) η i
  · obtain ⟨e, j⟩ := h.valid.env i; show Bf16.Grid y.entry.point (S.rat x.θ η)
    rw [(k x a.1).2.1.dy j, h.same.1]; exact grid_of_point point ..
  · rw [Summed, x.exact_iff rfl, forall₂_congr fun role _ => long x a role, show (∀ r ∈ s.roles, ∀ e, Ok e → _) ↔ ∀ q ∈
        (s.rules z).exact.zero, x.Nil q from
      ⟨fun u q j e o => Bf16.Site.parts_iff.1 (u · · e o) q j, fun u q j e o => Bf16.Site.parts_iff.2 (u · · e o) q j⟩]
    simp only [x.hold_iff, show (s.rules z).exact.sized = [(s.psi, 32)] from rfl, List.forall_mem_singleton]; tauto
theorem Yields.counted (h : Sited D g A hashed s y) (whole : s.entry.shape = .whole) {S} (z : Spec.Dy) (point : z.point ≤ s.entry.point)
    (k : ∀ x, H x → Spread x s.table.table g y.table ∧ Equals x D S (z.val x.W)) :
    Yields H (Site.equals.V y S none) (fun _ => True) (s.roles.map s.name) (Summed hashed s z) fun _ x =>
      (Titled x (s.name "size") g 0 y.value ∧ Titled x (s.name "highest") g 0 y.highest) ∧ x.Lodges y :=
  Declares.mono ((wholly h whole z point none nofun fun x a => ⟨(k x a).1, (k x a).2, .none⟩).mono .rfl fun _ _ => by simp) fun _ _ =>
    .imp_right (.imp_right (.imp_right fun u x m => (u x m).imp_left fun v => by constructor <;> simp [v, Bf16.Site.roles, whole]))
theorem Yields.floored (h : Sited D g A hashed s y) (store : s.entry.shape = .floor) {S} (z : Spec.Dy) (point : z.point ≤
    s.entry.point)
    (k : ∀ x, H x → Spread x s.table.table g y.table ∧ Equals x D S (z.val x.W)) :
    Yields H (Site.nearest.V y S) (·.axes.Perm A) (s.roles.map s.name) 
      (fun x => Summed hashed s z x ∧ (x.honest → ∀ e, Ok e → |s.entry.value (s.bits x.W e)| ≤ 2 ^ 128)) fun a x => Titled x (s.name "value")
        g 133 a ∧ x.Lodges y := by
  have v : "value" ∈ s.roles := by simp [Bf16.Site.roles, store]
  have p : s.entry.cell.valuePoint = 133 := by rw [Bf16.Entry.cell, store]; rfl
  have m : s.entry ∈ Bf16.allEntries := List.mem_append_left _ h.entry
  refine .mono (.bind (names' := []) (R' := fun x => (x.honest → ∀ e, Ok e → |s.entry.value (s.bits x.W e)| ≤ 2 ^ 128) ∧ True)
    (.equals' h z point none nofun fun x a => ⟨(k x a).1, (k x a).2, .none⟩) (fun _ => id) fun _ _ => 
    .made (makes_stored h.good.axes.2.1) fun a ⟨⟨e, _⟩, ⟨_, kind, _⟩, u⟩ => ?_) (by simp)
    fun x _ => by simp
  replace u θ := (u θ _ (.self h.laid.value.1)).carried
  refine fun _ _ _ c _ => .pure ⟨[.named _], ⟨.cons le_rfl ⟨trivial, rfl⟩ (.nil le_rfl), .cons' ⟨rfl, rfl, rfl, rfl⟩ (.nil
      ⟨rfl, rfl, rfl, rfl⟩), c⟩, e ▸ h.axes,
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
end Readable.Direct.Dy
