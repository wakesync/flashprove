-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Which sites lie on the tables that take a side. -/
import Dyadic.Nearest
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec Bfloat
variable [Setting] {D : Dict} {g : List Axes} {A : Axes} {y : Site.V} {s : Bf16.Site} {hashed : Bool} {x : Both} {name : String}
/-- The log has the site s, on the table of that name. -/
def Homed (name : String) (s : Bf16.Site) (x : Both) : Prop := ∃ y D g A hashed,
  x.lodged y ∧ y.table.table.name = name ∧ Sited D g A hashed s y ∧ Spread x s.table.table g y.table
theorem Sited.homed (h : Sited D g A hashed s y) (n : y.table.table.name = name) (l : x.Lodges y) (k : Spread x s.table.table g y.table) :
    Homed name s x := let ⟨_, _, _, l⟩ := l; ⟨_, D, g, A, hashed, l, n, { h with laid := { h.laid with } }, k⟩
/-- All these sites, each on the table name/key. -/
def AllHomed (name : String) (l : List Bf16.Site) (x : Both) : Prop := ∀ s ∈ l, Homed s!"{name}/{s.table.table.key}" s x
end Readable.Direct.Dy
