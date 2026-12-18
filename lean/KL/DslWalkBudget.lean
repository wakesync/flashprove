-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslWalkBudget.lean: the require lines that a frame takes. -/
import KL.DslRequire
import KL.DslWalkKit
namespace KL.Dsl
open Walk
/-- The lines that hold for all families. -/
def Spec.required (spec : Spec) : List Value := (match spec.families with | [family] => family.requires | _ => []) ++ spec.requires
/-- The lengths of keys that a frame of this context has. -/
def Spec.lengths (spec : Spec) : List Nat := if spec.context ≤ 1024 then [1024] else if spec.context ≤ 8192 then [1024, 4096, 8192] else [16384, 32768, 65536, 131072].filter (· ≤ spec.context)
/-- Each written stack has a layer with a causal mask in each whole group of four. -/
def Model.floored (family : Model) : Bool := family.layers.alternatives.all fun stack => stack matches .list _ &&
  (List.range (stack.items.length / 4)).all fun g => (List.range' (4 * g) 4).any fun i => Cost.causal ((stack.entry [i]).inLayer i).items
/-- The most heads that see earlier chunks in a group of four layers, by the bounds. -/
def Model.farHeads (family : Model) : Nat := let heads (layer : Value) := ((layer.parts.filter fun x => x.isNode "Attention" ∧ (x.field "mask").parts.any (·.isWord "causal")).map (Cost.size · "heads")).foldl max 0
  (family.layers.alternatives.map fun | .list l => ((List.range ((l.length + 3) / 4)).map fun g => ((List.range' (4 * g) 4).map fun i => heads ((l.getD i default).inLayer i)).sum).foldl max 0 | x => min 4 x.most * heads x).foldl max 0
def Spec.takesLine (spec : Spec) (line : Value) : Except String Unit := let far := 8192 < spec.context; let n (key : String) := (line.field key).number; let path := "require " ++ line.gist; do
  need ((Cost.numbers line).all (· < 2 ^ 40)) path "a bound of 2^40 or more isn't offered"
  if line.isNode "activations" then
    need (if far then n "head_weight" = 129 ∧ n "causal_weight" ∈ [2, 4, 8, 16] else n "head_weight" ≤ 129 ∧ n "causal_weight" = 0) path "offered: head_weight up to 129 without causal_weight, and past 8192 tokens head_weight = 129 with causal_weight = 2, 4, 8 or 16"
    need ((Cost.numbers line).length = 10 ∧ (far ↔ ¬(line.field "merge").isWord "none")) path "tail has three entries, and merge is written just past 8192 tokens"
  else if line.isNode "weights" then need ((line.field "pair").items.length = 3 ∧ (line.field "last").items.length = 3) path "pair and last have three entries"
  else need (far ∧ n "group" = 4 ∧ (line.isNode "causal_layer" ∨ line.isNode "causal_heads" ∧ n "max" ≤ 40)) path "offered past 8192 tokens, with group = 4 and max up to 40"
/-- A line has just the fields of its kind, with numbers. -/
def Cost.shaped : Value → Bool
  | .node "activations" [("head_weight", .int (.ofNat _)), ("causal_weight", .int (.ofNat _)), ("max", .int (.ofNat _)), ("tail", .list [.int (.ofNat _), .int (.ofNat _), .int (.ofNat _)]), ("checkpoints", .int (.ofNat _)), ("row_scalars", .int (.ofNat _)), ("merge", merge)] =>
    merge matches .int (.ofNat _) || merge.isWord "none"
  | .node "weights" [("pair", .list [.int (.ofNat _), .int (.ofNat _), .int (.ofNat _)]), ("last", .list [.int (.ofNat _), .int (.ofNat _), .int (.ofNat _)])]
  | .node "causal_heads" [("group", .int 4), ("max", .int (.ofNat _))] | .node "causal_layer" [("group", .int (.ofNat _))] => true
  | _ => false
/-- **The bounds that the commit program holds** (KL/MenuBudget). Past a chunk it asks for a causal layer in each whole group of int_transformer, so the text does too. -/
def Spec.budgets (spec : Spec) : Except String (List (List Nat)) := do
  spec.families.forM fun family => do
    let own := family.requires ++ spec.requires; let floor := own.any (·.isNode "causal_layer")
    own.forM spec.takesLine
    need (Cost.bounds own = Cost.bounds spec.required) "require" "in a family of a union only causal_layer is offered; write the other lines behind the union"
    need (floor → family.scheme = .transformer) "require causal_layer" "offered in int_transformer"
    need (8192 < spec.context ∧ family.scheme = .transformer → floor ∨ family.floored) "require causal_layer" "due past 8192 tokens, unless the written layers keep it"
    need (8192 < spec.context → own.any (·.isNode "causal_heads") ∨ family.farHeads ≤ 40) "require causal_heads" "due past 8192 tokens, unless the bounds keep 40"
    need (own.all Cost.shaped) "require" "a line has other fields than its kind"
  pure (Cost.bounds spec.required)
/-- The frame has keys of this length, in whole spans, and, if lines on activations are written, one that weighs heads as such a key does, or more. -/
def Spec.serves (spec : Spec) (rows : Nat) : Bool := let written := spec.required.filter (·.isNode "activations"); let n := (rows + 31) / 32 * 32
  n ∈ spec.lengths ∧ (written = [] ∨ written.any fun x => min n 8192 / 64 + 1 ≤ (x.field "head_weight").number ∧ (8192 < n → n / 8192 ≤ (x.field "causal_weight").number))
theorem Spec.budgets_ok {spec : Spec} {b} (h : spec.budgets = .ok b) : ∀ family ∈ spec.families, Cost.bounds (family.requires ++ spec.requires) = b ∧
    ∀ line ∈ family.requires ++ spec.requires, line.isNode "causal_layer" → family.scheme = .transformer ∧ 8192 < spec.context ∧ (line.field "group").number = 4 := fun family m => by
  obtain ⟨_, a, e⟩ := bind_ok h; cases e
  obtain ⟨_, t, a⟩ := bind_ok (forM_ok a family m); obtain ⟨_, x, a⟩ := bind_ok a; obtain ⟨_, y, -⟩ := bind_ok a
  refine ⟨of_decide_eq_true (need_ok x), fun line k c => ⟨of_decide_eq_true (need_ok y) (List.any_eq_true.2 ⟨line, k, c⟩), ?_⟩⟩
  obtain ⟨_, -, u⟩ := bind_ok (forM_ok t line k)
  have n {s} (d : s ≠ "causal_layer") : ¬line.isNode s = true := fun z => by unfold Value.isNode at c z; split at c; exact d ((of_decide_eq_true z).symm.trans (of_decide_eq_true c)); cases c
  rw [if_neg (n (by decide)), if_neg (n (by decide))] at u; exact (of_decide_eq_true (need_ok u)).imp_right And.left
end KL.Dsl
