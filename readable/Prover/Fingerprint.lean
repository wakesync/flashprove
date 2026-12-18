-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of fingerprints. -/
import Prover.Mind
import Direct.Twins.Factors
import Direct.FingerprintMath
noncomputable section
namespace Readable
open KL Direct
variable [Setting]
local notation "c" => Setting.parameters.cards

/-- 128 numbers that lie on (card, i, b). -/
def Direct.SecretV.numbered (x : SecretV) (μ : Meanings) (b j : ℕ) : F := x.at μ 1 [j / (128 / c), j % (128 / c), b]
def Printed.V.slab (t : Printed.V) : Slab := t.toTable.slab t.firstChunk
def Printed.V.forms (t : Printed.V) : List Form := (t.queried.head?.elim t.toTable (·.1.table.toTable)).coded
/-- What is printed of a column: its rows, or its forms and then zeros. -/
def Printed.V.code (t : Printed.V) (x : ℕ → F) : ℕ → F := if t.forms.isEmpty then x else
  formRow t.toTable.slots t.forms.length t.toTable.width (fun form plane => (t.forms[form]!.coef plane).num) x
def Fingerprint.V.shown (f : Fingerprint.V) (θ : Tabs F) : Tabs F := fun id =>
  (f.tables.find? fun t => t.toTable.id = id ∧ t.forms ≠ []).elim (θ id) fun t l =>
    t.code (t.slab.entry θ l[0]! l[1]! l[2]! (l[3]! / t.slab.rows) · l[4]!) (l[3]! % t.slab.rows)
def Fingerprint.V.slabs (f : Fingerprint.V) : List Slab := f.tables.map (·.slab)
def Fingerprint.V.coins (f : Fingerprint.V) : Factors Values := f.polynomials.map (·.2.entry)

namespace Direct.Mind
variable (m : Mind)
def tables (h : Hid) : Tabs F := fun id => m.get "table" id h
def N (f : Fingerprint.V) (h : Hid) : Bivariate := trueN f.slabs c f.coins (f.shown (m.tables h))
def sayWhole (x : ℕ) (P : Hid → Bivariate) : Mind := m.say fun h l => (P h).co (l[0]! / x) (l[0]! % x)
def fillDigits (y x : ℕ) (P : Hid → Bivariate) (room : SecretV) : Mind :=
  m.fill room fun h l => digitOfReduced y x (P h) (128 / c * l[0]! + l[1]!) l[2]!
def fillHalves (P : Hid → Bivariate) (room : SecretV) : Mind :=
  m.fill room fun h l => halfOfReduced 6 384 (P h) (128 / c * l[0]! + l[1]!)

at_hint "N" b : Fingerprint => fun m => m.sayWhole 384 (m.N b)
at_hint "parities" b : Fingerprint × Secret => fun m => m.fillDigits 6 384 (m.N b.1) b.2
at_hint "halves" b : Fingerprint × Secret => fun m => m.fillHalves (m.N b.1) b.2
end Direct.Mind
end Readable
