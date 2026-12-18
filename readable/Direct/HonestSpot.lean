-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The states under the descent, for the honest prover. -/
import Direct.Stages
import Direct.HonestKit
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]

def Ledger.tables (L : Ledger) (h : Hid) : Tabs F := (L.mind.get "table" · h)
/-- The states under the descent, the ledger, and what odd keys mean. -/
structure Spot' where
  (w : All) (L : Ledger) (ν : Hid → Meanings)
/-- What the layers I, B and S add to the claim. -/
abbrev Owing := Hid → Decoding → Meanings → F
namespace Spot'
variable (a a' : Spot')
abbrev o := a.w.2.o
abbrev s := a.w.2.s
def Means (h : Hid) (D : Decoding) (μ : Meanings) : Prop := a.L.Allows h D μ ∧ ∀ k, Odd k → a.s.Fixed k → μ k = a.ν h k
/-- O, D and the row values are in order. -/
structure Base : Prop where
  (sure : a.o.Sure a.s a.L) (tables : a.L.Settled a.L.tables) (d : a.w.2.d.Fine a.s)
  rows : ∀ id x, a.w.1.Has id x → x.table.id = id ∧ (∀ h, x.Fine (a.ν h) (a.L.tables h) a.s) ∧ ∀ id' y, a.w.1.Has id' y → x.z.key = y.z.key → x = y
def Claim (y : Owing) : Prop := ∀ h (D : Decoding) μ, a.Means h D μ → a.L.valid h → a.o.Holds μ a.s (y h D μ + a.w.2.d.owed μ)
/-- Steps of the descent lead from a to a'. -/
structure Past (light : Prop) : Prop where
  (after : a.o.After a.s a.L a'.o a'.s a'.L) (frame : a.o.Frame a.L a'.o a'.s a'.L) (light : light → a.o.Light a.s a.L a'.o a'.s a'.L)
  (S : a'.w.1 = { a.w.1 with rowValues := a'.w.1.rowValues }) (b : a'.w.2.b = a.w.2.b) (i : a'.w.2.i = a.w.2.i)
  d : a'.w.2.d.queries = a.w.2.d.queries ∧ a'.w.2.d.links = a.w.2.d.links
  rows : ∀ id x, a.w.1.Has id x → a'.w.1.Has id x
  odd : ∀ h k, a.s.Fixed k → a'.ν h k = a.ν h k
/-- New states of O and P, and a new ledger. -/
abbrev below (o : Oracles.V) (s : State) (L : Ledger) : Spot' := ⟨(a.w.1, a.w.2.b, a.w.2.d, a.w.2.i, o, s), L, a.ν⟩
variable {a a'} {a'' : Spot'} {light : Prop}
theorem Past.refl : a.Past a light := ⟨after_refl.1, after_refl.2.1, fun _ => after_refl.2.2, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun _ _ => id, fun _ _ _ => rfl⟩
theorem Past.trans (h : a.Past a' light) (g : a'.Past a'' light) : a.Past a'' light :=
  ⟨after_trans h.after g.after, frame_trans h.after g.after h.frame g.frame, fun l => light_trans (h.light l) (g.light l), by rw [g.S, h.S],
    g.b.trans h.b, g.i.trans h.i, ⟨g.d.1.trans h.d.1, g.d.2.trans h.d.2⟩, fun i x m => g.rows i x (h.rows i x m), fun x k f => (g.odd x k (h.after.fixed k f)).trans (h.odd x k f)⟩
theorem Past.tables (h : a.Past a' light) : a'.L.tables = a.L.tables := by unfold Ledger.tables; rw [h.after.registers _ (by decide)]
theorem Past.means (h : a.Past a' light) {x D μ} (m : a'.Means x D μ) : a.Means x D μ :=
  ⟨(h.after.allows x D μ m.1).1, fun k u f => (m.2 k u (h.after.fixed k f)).trans (h.odd x k f)⟩
theorem Past.valid (h : a.Past a' light) {x D μ} (m : a'.Means x D μ) (v : a'.L.valid x) : a.L.valid x := (h.after.le.good x ⟨m.1.path, v⟩).2
theorem Base.below (h : a.Base) {o s L} (sure : Oracles.V.Sure o s L) (after : a.o.After a.s a.L o s L) (frame : a.o.Frame a.L o s L)
    (l : light → a.o.Light a.s a.L o s L) : a.Past (a.below o s L) light ∧ (a.below o s L).Base :=
  have p : a.Past (a.below o s L) light := { Past.refl (a := a) (light := light) with after, frame, light := l }
  ⟨p, sure, p.tables ▸ h.tables.mono after.le, ⟨h.d.1, fun q m => (h.d.2 q m).imp_right (after.fixed _)⟩, fun i x m => (h.rows i x m).imp_right <| .imp_left
    fun f g => p.tables ▸ { f g with z := (f g).z.imp_right (.imp_right (.imp_left (after.fixed _))) }⟩
end Spot'
end Readable.Direct
