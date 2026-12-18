-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the power constraint. -/
import Prover.Third.Net
noncomputable section
namespace Readable.Direct.Thd
open KL hiding Lot Sieve
open Finset Readable.Chain Thd.Chain Thd.Sumcheck
twin_structureT OnLevel
inherit_typeT Net
inheritT Chain.Sums.toNet
variable [Setting]
@[denT] theorem den_foldrM {ω α β} [Sem α β] {f : ℕ → α → Chain.G α} {g a b} {l : List ℕ} (h : den ω f g) (u : den ω a b) :
    den ω (l.foldrM f a) (l.foldrM g b) := by unfold List.foldrM; twinT
twinT OnPages.total Chain.Arr.total OnLevel.ones descendTree
variable [M : Far] {ω : World}
@[denT] theorem den_picks {a : Net} {b} (h : den ω a b) : den ω a.picks (LeafV.of b.picks) := den_of h.2.1
@[denT] theorem den_wires {a : Net} {b} (h : den ω a b) : den ω a.wires (LeafV.of b.wires) := den_of h.1
@[denT] theorem den_inverses {a : Chain.Sums} {b x y} (h : den ω a b) (g : den ω x y) : den ω (a.inverses x)
    (V.define ⟨[b.ks, b.bits], Gf.exp ∘ onFirst fun k => onFirst fun n => onNone (-(2 ^ n * logsOf y k))⟩) := by
  rw [← show a.ks = _ from h.2.2.1, ← show a.bits = _ from h.2.2.2.1]
  refine den_exp ?_
  rintro _ le _ _ (_ | ⟨k, _ | ⟨n, _ | _⟩⟩); rotate_right; iterate 3 exact .zero
  refine ((log_two n).mul ?_).neg
  obtain g | _ := g; exacts [log_halves (Sem.mono le g).1 (.cons k .nil), log_two (by twin)]
twinT Sums.powerRule Sums.powerRules
end Readable.Direct.Thd
