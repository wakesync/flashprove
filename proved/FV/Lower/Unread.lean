-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Leaves that no check depends on. A schedule may define many, and some are far too large to lower. -/
import FV.Lower.Known
import KL.Ops
namespace FV.Low

/-- Each leaf that is computed, the last first, with the leaves that it reads; and the claims at the end. -/
def computed : KL.Ops → List (ℕ × List ℕ) → List (ℕ × List ℕ) × List KL.Claim
  | .define id _ body rest, l => computed rest ((id, KL.ids body) :: l)
  | .ghost id g rest, l => computed rest ((id, g.ids) :: l)
  | .draw _ _ _ rest, l | .send _ _ rest, l | .commit _ _ _ rest, l | .query _ _ _ _ _ _ rest, l | .routine _ _ rest, l => computed rest l
  | .check claims, l => (l, claims)
  | .reject, l => (l, [])
/-- The leaves on which the schedule's claims and these later ones depend. It is only a choice: if one is missing, the lowering fails. -/
def needed (later : List KL.Claim) (ops : KL.Ops) : Std.HashSet ℕ := let (leaves, claims) := computed ops []
  leaves.foldl (fun s q => if s.contains q.1 then s.insertMany q.2 else s) (.ofList ((claims ++ later).flatMap (KL.ids ·.terms)))

/-- Leaf i gets a new value, which m gives if it is wanted. -/
@[inline] def Known.renew (k : Known) (i : ℕ) (wanted : Bool) (m : M Leaf) : M Known :=
  if wanted then k.set i <$> m else pure { k with leaves := k.leaves.erase i }

theorem Known.renew_ok {k : Known} {ν σ ρ} (h : k.Holds ν σ ρ) {i wanted x} {m : M Leaf} (g : m.Post ν (·.Is ν x)) :
    (k.renew i wanted m).Post ν (·.Holds ν (Function.update σ i x) ρ) := by
  refine .ite (fun _ => .map (g.mono fun _ => h.set i)) fun _ => .pure ⟨fun {j _} e => ?_, h.draws⟩
  simp only [Std.TreeMap.getElem?_erase, compare_eq_iff_eq] at e
  split_ifs at e with same
  rw [Function.update_of_ne (Ne.symm same)]; exact h.leaves e
end FV.Low
