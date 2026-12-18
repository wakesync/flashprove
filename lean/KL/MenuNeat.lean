-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuNeat.lean: tests of a class's text and lines, run in the walk; they serve completeness. -/
import KL.NarrowNeat
import KL.CcView
namespace KL.Eval.General
open Narrow
open Dsl (Value Model)
def table (b : Bool) : String := if b then "angles1" else "angles0"
variable (X : Scope)
def homeless (s : Value) : Bool := (vars s.parts).all fun x => !X.roles.lookup x matches some (.home _)
def turning : Value → Bool | .once x body => (∃ b, X.roles.lookup x = some (.home (table b))) ∧ homeless X body | s => s = .word "none"
def plainBlock : Value → Bool
  | s@(.node _ l) => (l.all fun q => if q.1 = "pos" then (s.field q.1).alternatives.all (turning X) else homeless X (s.field q.1)) | _ => false
/-- **The test**: the variables of the two tables stand in pos alone. -/
def turnsPlain (m : Model) : Bool := ((X.roles.filter (·.2 matches .home _)).map (·.2)).Nodup ∧ piles 64 (plainBlock X) m
end KL.Eval.General
namespace KL.Menu
open Spec Narrow Eval Levers
open Dsl (Value Model)
variable [Depth]
namespace Views
omit [Depth] in
/-- So many groups may cost less in three parts than in two. -/
def dear (n : ℕ) : Bool := 64 < n ∧ n ≤ 96 ∧ 6 ∣ n
/-- The place reads the host's keys, its masks lie on the text's first axis, and the least parts are the cheapest. -/
def homely (S : Spot) (v : List ℤ) : Bool := (∀ k ∈ S.keys ++ S.masks.flatMap fun m => [m.key, m.name.key], Spec.hosted k) ∧ (S.counted = (S.axes.headD []).filterMap (·.2) ∧ S.counted.length ≤ 2) ∧
  (S.joined ∧ Depth.budgets ≠ [] → ¬dear (v.headD 0 * v.getD 1 0).toNat)
@[noinline] def toolsOf (K : Kit) : Tools := ⟨[Levers.tokens, pin K], fun _ p v => (spotAt K p).all (homely · v)⟩
def tools (D : Llama.Dial) : Tools := toolsOf (kit D)
end Views
def latent (b : Value) : Bool := b.isNode "MoE" → Narrow.among 1 Depth.picks.1 1 (b.field "top_k") ∧ (b.field "expert" matches .node ..) ∧ Narrow.among 1 8192 Depth.grain ((b.field "expert").field "hidden")
def seesAll (s : Value) (i : ℕ) : Bool := (blocksOf (layerAt s i)).all fun b => b.isNode "Attention" → b.field "mask" = .word "causal"
def causalFloor (spec : Dsl.Spec) (m : Model) : Bool := ((m.requires ++ spec.requires).any fun x => x.isNode "causal_layer" ∧ (x.field "group").number = 4) ∨
  m.layers.alternatives.all fun s => (List.range (s.most / 4)).all fun g => (List.range 4).any fun j => seesAll s (4 * g + j)
def present : Dsl.Scheme → Bool | .transformer => Depth.ints | .hybrid => Depth.super | .general => Depth.broad | _ => false
def fitting (spec : Dsl.Spec) (m : Model) : Bool := (present m.scheme ∧ m.field "vocab" = .int tokens ∧ m.field "context" = .int Depth.context) ∧
  piles layers (m.scheme = .hybrid → latent ·) m ∧ (m.scheme = .transformer → m.field "range_check" = .word "commit_proof" ∧ (Depth.far → causalFloor spec m))
/-- **A test on the text**, in the walk. -/
def _root_.KL.Dsl.Spec.plainly (spec : Dsl.Spec) (D : Llama.Dial) : Bool := (spec.families.zipIdx 1).all fun q => fitting spec q.1 ∧ (q.1.scheme = .general → General.turnsPlain (scope (Views.Wide.host (Views.kit D)) q.2 q.1) q.1)
end KL.Menu
