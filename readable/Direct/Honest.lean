-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover passes, and its messages hide. -/
import Prover.Open
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function

/-- Whom a state of the prover serves (own arrays and mask), and the notes of the whole run. -/
structure Aim where
  serves : Hid → (ℕ → Values) → Prop
  noted : List ℕ → Prop
/-- Without further messages, the shared checks can pass. -/
def Tree.Passes : Tree → Prop
  | accept _ => True
  | any next | strings _ _ next | reveal _ _ _ next | given _ next | pick _ _ next => ∃ x, (next x).Passes
  | toss next | foretell _ _ next | note _ next | ghost _ next | own _ next | vouch _ next => next.Passes
  | check passes next => passes ∧ next.Passes
  | _ => False
/-- Entries of narrow arrays are cut to words. -/
def narrowed (narrow : Bool) (x : Values) : Values := fun l => if narrow then ((x l).val % 2 ^ 64 : ℕ) else x l
namespace Ledger
variable (L : Ledger)
def message (shape : List ℕ) (narrow : Bool) (h : Hid) : Values := clip (tops shape) (narrowed narrow (L.mind.next h))
def oracle (veil : Veil) (id n rows : ℕ) (narrow : Bool) : Rows := ⟨veil, id, n, rows, narrow, fun h => narrowed narrow (L.mind.next h)⟩
/-- Values of an oracle's rows are shown, or sealed. -/
def shows (sealed : Bool) (id : ℕ) (shape : List ℕ) (w : Rows) (m : Hid → Values) (x : Values) : Ledger :=
  if sealed then L.seal id m fun l => w.covers (l.getD 1 0) ∨ ¬In l (tops shape) else L.said m x
end Ledger
variable [Setting] (A : Aim)
/-- **Complete and hiding.** Public values are constants along a path, and secrets are functions of the prover's state.
Nothing is asked where no state leads. -/
def Tree.Honest : Tree → Ledger → Prop
  | accept _, L => L.Closed
  | fail, _ => True
  | any next, L | strings _ _ next, L | pick _ _ next, L => ∀ x, (next x).Honest L
  | toss next, L => next.Honest L
  | foretell key l next, L => Setting.future key = l → next.Honest L
  | given fact next, L => ∀ x, fact x → (next x).Honest L
  | ghost f next, L => next.Honest (L.think f)
  | note l next, L => A.noted l → next.Honest L
  | vouch x next, L => (∀ h, L.path h → x.Right) ∧ next.Honest L
  | check passes next, L => (∀ h, L.good h → passes) ∧ next.Honest L
  | own passes next, L => (∀ h, L.good h → ∀ mine, A.serves h mine → passes mine) ∧ next.Honest L
  | send shape narrow sealed cover next, L => (∃ h, L.path h) → let m := L.message shape narrow
    ¬L.ended ∧ ∀ id, L.new id → match cover with
    | .masked => ¬sealed ∧ (narrow → shape.tail = [2]) ∧
        ∃ cells, L.Free narrow shape cells ∧ ∀ x, (next id x).Honest ((L.mask id shape cells).said m x)
    | .bare => ¬sealed ∧ ∃ x, (∀ h, L.path h → m h = x) ∧ (next id x).Honest L
    | .solved => sealed ∧ ∀ x, (next id x).Honest (L.seal id m (¬In · (tops shape)))
    | .answers o z => ∃ w ∈ L.words o, shape = w.shape ∧ narrow = w.narrow ∧ (sealed ∨ ∀ r, w.covers r) ∧
        ∀ x, (next id x).Honest (L.shows sealed id shape w (w.answers · z) x)
    | .late z => ¬sealed ∧ ∃ n keys, shape = n :: (bif narrow then [2] else []) ∧ L.Unspent n keys ∧ (L.late id = none → ∀ x,
        (next id x).Honest ((L.maskLate id (lateMod narrow z) n keys).said (L.mind.lately narrow z n keys) x))
  | commit n rows narrow veil next, L => (∃ h, L.path h) → ¬L.ended ∧ ∀ id, L.new id →
      ∀ f, (next id f).Honest (L.keep (L.oracle veil id n rows narrow))
  | query o f M t n rows sealed next, L => (∃ h, L.path h) → ¬L.ended ∧ ∀ id, L.new id →
      if o = indexWord then ¬sealed ∧ (next id (V.columns f M t n rows)).Honest L else
      ∃ w ∈ L.words o, n = w.n ∧ rows = w.rows ∧ (sealed ∨ ∀ r, w.covers r) ∧
        ∀ x, (next id x).Honest (L.shows sealed id [t, rows] w (fun h => V.columns (w.word h Setting.ground) M t n rows) x)
  | reveal id _ _ next, L => (∃ h, L.path h) → L.Closed ∧ ∃ q ∈ L.sealed id,
      (∀ x y, (∀ l, q.2 l → x l = y l) → (next x).Passes → (next y).Passes → x = y) ∧
      ∀ x, (next x).Honest { L.said q.1 x with ended := True }
theorem Tree.Honest.of_empty : ∀ (t : Tree) {L : Ledger}, (¬∃ h, L.path h) → t.Honest A L := by
  intro t
  induction t <;> intro L e
  case accept => exact fun h _ s => (e ⟨h, s.left⟩).elim
  case fail => trivial
  case send | commit | query | reveal => exact fun x => (e x).elim
  case check ih | own ih => exact ⟨fun h g => (e ⟨h, g.1⟩).elim, ih e⟩
  case vouch ih => exact ⟨fun h g => (e ⟨h, g⟩).elim, ih e⟩
  case given ih => exact fun _ _ => ih _ e
  case any ih | strings ih | pick ih => exact fun _ => ih _ e
  case note ih | foretell ih => exact fun _ => ih e
  all_goals rename_i ih; exact ih e
end Readable.Direct
