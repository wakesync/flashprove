-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables and stored tensors of a kind of block, in its zone. -/
import Direct.MenuZone
import Direct.ZoneGadgets
import KL.MenuIntsBody
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
variable [Setting] [M : Outline]
/-- Masks as the families ints and wide have them. -/
class Usual (K : Masks) : Prop where
  lacks : K.Lacks [0, 1, 2, 3, 7, 8, 9]
  closed : K.switch.free = []
  stored : ∀ i, ∀ k ∈ KL.Sized.stores, K.stored ⟨.cell, i, k⟩
/-- Y is a part of Z, with the same channels. -/
def Zone.Part (Y Z : Zone) : Prop := (Y.up → Z.up) ∧ ∀ v ∈ Readable.bare channels, Y.live v = Z.live v
/-- A table with an entry for each token of m and index of the axes. -/
structure Tabled (t : Grid.V) (m : Menu.View) (on : Axes) (fields : List (String × ℕ)) (hashed : Bool) : Prop extends FieldsOn t fields hashed where
  sized : (Grid.sized.V t).Perm (m.tokens ++ on)
variable {Z : Zone} {m : Menu.View} {on : Axes} {t : Grid.V} {fields : List (String × ℕ)} {hashed : Bool} {B : Batch} [S : Classy B]
omit M S in
theorem FieldsOn.axes (T : FieldsOn t fields hashed) : Readable.bare (Grid.sized.V t) = Grid.axes.V t :=
  bare_masked.trans T.fair.axes.2.1.unmasked.bare
theorem Usual.exact (K) [h : Usual K] (E : Dict) : Exactly K (E ++ Seats.dict B) (varsOf (Nemotron.tok B E.vars)) :=
  .tok (fun q m k => h.lacks q m (by simp at k ⊢; omega)) E fun _ => .rfl
variable (Z) [Inner Z m]
include S Z
theorem Inner.bare_with : Readable.bare (m.tokens ++ on) = Model.tokens ++ Readable.bare on := by rw [bare_append, Inner.tokens (Z := Z)]
theorem Inner.fitted [Z.Marks on] : Fitted (m.tokens ++ on) := (Zone.Marks.sized (Z := Z)).1.1
theorem Tabled.axes' (T : Tabled t m on fields hashed) : (Grid.axes.V t).Perm (tokens ++ Readable.bare on) := by
  rw [← T.axes, ← Inner.bare_with Z (m := m)]; exact T.sized.map _
theorem Tabled.laid (T : Tabled t m on fields hashed) {more : List Axes} (p : (Readable.bare on).Perm more.flatten) :
    Covers (Seats.groups B ++ more) (Grid.axes.V t) := covers_tok T.fair.axes.1 ((T.axes' Z).trans (p.append_left _))
theorem Stores.laid {y a} (s : Stores y (m.tokens ++ on) a) {more : List Axes} (p : (Readable.bare on).Perm more.flatten) :
    Covers (Seats.groups B ++ more) (Readable.bare (m.tokens ++ on)) := covers_tok s.1.1.2.1 ((Inner.bare_with Z (m := m)).symm ▸ p.append_left _ :)
omit [Inner Z m]
section
variable [Booked] [Kinded Z m] [Z.Marks on] {K : Masks} [Usual K] {H R post : Known} {l : Log} {names : List Nm} {tabs : List Tab} {n : Nm} {w : ℕ} (E : Dict)
  (V : (E ++ Seats.dict B).Valid) (p : (Readable.bare on).Perm E.axes)
include V p
/-- A table of the kind, with a variable of E for each index past the token. -/
theorem Tells.sited (T : Tabled t m on fields hashed) (width : t.table.width = w ∧ 0 < w) (fresh : ∀ v ∈ E.vars, v.name ≠ 94)
    (f : ∀ x, H x → Fit' K Z x (E ++ Seats.dict B)) : let g := Seats.groups B ++ E.map (·.2); let c : Spec.Cell := ⟨n, Nemotron.tok B E.vars⟩
    Tells (fun x => H x ∧ (Spread x n g t ∧ Unlit x n g t) ∧ SitsOn Z x (E ++ Seats.dict B) t c) l names R tabs post →
    (t.table.hashed = false → Pins (fun x => H x ∧ ∀ u ∈ .table t n g :: l, u.Given x) tabs t n g (.table t n g :: l)) →
    Tells H (.table t n g :: l) (n :: names) (fun x => (x.Bits (c, w) ∧ Both.Dim K x (c, w)) ∧ R x) tabs post :=
  tableK V (spells_with E rfl fun _ => id) T.fair (spans_kind E p T.sized) (T.laid Z (by rwa [← List.flatMap_def])) width ⟨Usual.exact K E, fun v k => by
    simp only [Usual.closed, Free.plane, Free.tok, Free.token, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with (rfl | rfl | rfl | rfl) | k; exacts [nofun, nofun, nofun, nofun, fresh v k]⟩ f
/-- A stored tensor of the kind. -/
theorem Tells.stored {y a} (z : Spec.Ex) (st : Stores y (m.tokens ++ on) a) (o : K.stored n ∧ z.free ⊆ varsOf (Nemotron.tok B E.vars))
    (s : ∀ x, H x → Fit' K Z x (E ++ Seats.dict B) ∧ Eqs Z x (E ++ Seats.dict B) a ((K.sums z).val x.W)) : let g := Seats.groups B ++ E.map (·.2)
    Tells (fun x => H x ∧ NamedOn x n g (m.tokens ++ on) y) l names R tabs post →
    Tells H (.kept y n g :: l) (n :: names) (fun x => x.Zero (K.rule (.leaf n (Nemotron.tok B E.vars) - z)) ∧ R x) tabs post :=
  keptK V z (spells_with E rfl fun _ => id) st (st.laid Z (by rwa [← List.flatMap_def])) (spans_kind E p .rfl) ⟨o.1, Usual.exact K E, o.2⟩ s
end
variable [Booked] [Menu.Reach] (x : Site.V) [Inner Z x.m] [Z.Marks on]
theorem Does.siteTable (n g) {name} (ne : on ≠ [] ∧ on.getLast!.masks = []) : Does (Site.table.V x name on fields hashed) fun t l =>
    l = [.table t n g] ∧ Tabled t x.m on fields hashed ∧ Grid.sized.V t = x.m.tokens ++ on := by
  have e : ∀ k, card :: [] ++ x.m.tokens.tail ++ on.dropLast.take k ++ on.dropLast.drop k ++ [on.getLast!] = x.m.tokens ++ on := fun k => by
    rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast ne.1)]; conv_rhs => rw [← List.dropLast_concat_getLast ne.1]
    simp [Menu.View.tokens]
  unfold Site.table.V; simp only [List.splitAt_eq]; generalize firstSlot _ _ = k
  refine (Does.tableOn n g ((Inner.fitted Z (m := x.m) (on := on)).sub fun a m => e k ▸ ?_) (by simpa [Unmasked] using ne.2)).mono
    fun t l ⟨a, b, c, _⟩ => ⟨a, ⟨b, .of_eq (c.trans (e _))⟩, c.trans (e _)⟩
  exact List.mem_append_left _ (List.mem_cons_of_mem _ m)
theorem Does.siteWords (n g) {name} : Does (Site.words.V x name on fields) fun t l => l = [.table t n g] ∧ Tabled t x.m on fields true := by
  have e k : (card :: [] ++ [x.m.slot, span] ++ on.take k ++ on.drop k ++ [Model.pos]).Perm (x.m.tokens ++ on) := by
    simp [Menu.View.tokens, S.position]
  unfold Site.words.V; simp only [List.splitAt_eq]; generalize firstSlot _ _ = k
  refine (Does.tableOn n g ((Inner.fitted Z (m := x.m) (on := on)).sub fun a m => (e k).subset ?_) (by simp [Unmasked, Model.pos, axis])).mono
    fun t l ⟨a, b, c, _⟩ => ⟨a, b, c ▸ e _⟩
  exact List.mem_append_left _ (List.mem_cons_of_mem _ m)
theorem Does.siteStore (n g) {name a} : Does (StateT.lift (Site.store.V x name a on)) fun y l =>
    l = [.kept y n g] ∧ Stores y (x.m.tokens ++ on) a := storedOn n g (Inner.fitted Z)
end Readable.Direct
