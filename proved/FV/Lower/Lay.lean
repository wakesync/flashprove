-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Jobs, laid in a register. -/
import FV.Lower.Places
import FV.Lower.Tables
import FV.Lower.Wires
import FV.Lower.Switch
import FV.Lower.Polys
import FV.Lower.Ladder
import FV.Lower.Tensor
import FV.Lower.Stages
namespace FV.Low
open KL (Var)

def later (R : Base) : Pass :=
  (solveFused R).andThen <| (places R).andThen <| beforeBits.andThen <| (tables R).andThen <| (tensors R).andThen <| (matrices R).andThen <|
    (weighed R).andThen <| (wires R).andThen <| (switched R).andThen (Contract.sumsFirst R)
/-- What the job costs by itself, if this pass comes first. Nothing is written. -/
def trial (R : Base) (first : Pass) (j : Job) : M ℕ := fun s =>
  .ok (match (first.andThen <| (later R).andThen (Contract.ready R)) j { inputs := s.inputs + s.code.size } with
    | .ok js t _ => t.code.foldl (· + Encode.cost ·) (js.map (5 * vol ·.vars)).sum | _ => 2 ^ 60) s fun _ h => h
/-- The ladder's plan is a guess, so other ways are tried if it comes dear. They must be much cheaper, as jobs share code. -/
def passes (R : Base) (jobs : ℕ) : Pass := Pass.andThen (q := later R) fun j =>
  if (R matches .late _) ∧ 64 ≤ vol j.vars then do
    let bold ← if vol j.vars < 4096 then pure 0 else trial R (ladder R (64 ≤ jobs, true)) j
    let others ← if bold < 20000 then pure (bold, bold) else do pure (← trial R (ladder R (64 ≤ jobs, false)) j, ← trial R (pure [·]) j)
    if 3 * others.2 < 2 * min bold others.1 then pure [j] else ladder R (64 ≤ jobs, 2 * bold ≤ 3 * others.1) j
  else pure [j]
def entry (q : ℕ × ℕ) : Job := ⟨q.1, [], [⟨q.2, []⟩], []⟩
/-- Each job has one index. -/
def lay (R : Base) (size : ℕ) (js : List Job) : M Reg := let words := js.map (·.coef.toNat % 2 ^ 128)
  if (R matches .late _) ∧ size = js.length ∧ (js.zip words.zipIdx).all fun q => Polys.same q.1 (entry q.2) then const R words else
  (passes R js.length).all js >>= fun js => gathered R js >>= layPlain R size
end FV.Low
