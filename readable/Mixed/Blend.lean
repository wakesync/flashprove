-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The function with all kinds at the text's sizes, and what is known ahead of a layer. -/
import Dyadic.Fit
import Dyadic.Attention
import Mixed.ScanShape
import Mixed.ExpertsKit
import Mixed.Homed
import KL.MixLine
noncomputable section
namespace Readable
open KL KL.Spec KL.Bf16 Direct Model
open Nemotron (each)
variable [M : Mixed]
def Mixed.blend : Mix.Whole := ⟨{ Direct.Dy.whole with starts := true }, M.sizes.laid M.frame⟩
namespace Direct.Dy
abbrev plan' : Mix.Plan := M.sizes.plan M.frame
class Blends : Prop extends Dy.Suits where
  (sizes : M.sizes.ok M.frame batch) (mix : M.frame.mix = []) (flat : M.packed = false) (pool : 128 ∣ M.sizes.pool)
  marks : Readable.volume Mixed.mark = max M.spans 32
variable [B : Blends]
instance : Spanned := ⟨Slotted.broad, B.longest⟩
instance : Scans := ⟨(of_decide_eq_true B.sizes).1.2.1, B.flat, B.marks⟩
instance : Manifold := ⟨(of_decide_eq_true B.sizes).1.2.2, B.pool⟩
omit B
/-- Each head's bit is whole. -/
def Woken (i : ℕ) (W : Spec.World) : Prop := ∀ e, Ok e → Bf16.Grid 0 ((weights i "awake" (each [M.frame.head])).val W e)
/-- The sites that take a side, by kind. -/
def tenantSites (i : ℕ) : List (List Bf16.Site) := let Z := M.frame; let K := scan; let E := several; let _ := reached
  [[scores Z batch i, queries Z batch i, keys Z batch i, values Z batch i, mixes Z batch i],
    [K.gates batch i, K.xGates batch i, K.xs batch i, K.bcGates batch i, K.lows batch i, K.outs batch i],
    [gateSite Z batch i false, neuronSite Z batch i false, gateSite Z batch i true, neuronSite Z batch i true],
    [E.commons batch i, E.squares batch i]]
end Direct.Dy
end Readable
