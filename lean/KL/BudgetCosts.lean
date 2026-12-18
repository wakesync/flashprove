-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BudgetCosts.lean: what blocks cost against the require lines of a class (spec/semantics/class.md). -/
namespace KL.Budget

/-- What a layer may have. int_transformer: the layer, MoE, a causal mask. int_general: the layer, experts, four further norms. int_hybrid: Mamba2 in two formats, Attention, MoE with neurons in steps of 256 or 384. Each place has a stream, also past the depth. -/
inductive Kind | stream | layer | routed | causal | tiled | ranked | queryNorm | keyNorm | outNorm | downNorm | mamba | narrow | wide | attention | latent | fine | coarse
deriving DecidableEq
/-- Sizes, in steps. width: d_model / 512. keys and queries: kv_heads / 4 and heads / kv_heads, in int_hybrid kv_heads and heads / kv_heads / 4, in int_general heads / 4 and none.
A layer's own neurons are parts × groups of 128. neurons: an expert's, in its step. experts: in 32s, and else in 8s. chosen: top_k. Mamba2 has so many scans (groups) of 2 × pairs heads. shared: in 256s. -/
inductive Size | width | keys | queries | parts | groups | neurons | experts | chosen | scans | pairs | shared | bytes
deriving DecidableEq
/-- By layer: what is there, and its sizes. -/
structure Counts where
  has : Nat → Kind → Bool
  size : Nat → Kind → Size → Nat
/-- A factor times sizes, each divided and rounded up. -/
structure Cost where
  (kind : Kind) (factor : Nat) (sizes : List (Size × Nat))
deriving DecidableEq
def up (x d : Nat) : Nat := (x + d - 1) / d
def Cost.at (x : Cost) (N : Counts) (i : Nat) : Nat := if N.has i x.kind then x.factor * (x.sizes.map fun q => up (N.size i x.kind q.1) q.2).prod else 0
/-- The costs of these layers add up to at most the bound. -/
structure Line where
  (costs : List (Nat × Cost)) (most : Nat)
deriving DecidableEq
def Line.sum (l : Line) (N : Counts) : Nat := (l.costs.map fun q => q.2.at N q.1).sum

open Kind Size
def whole (kind : Kind) (factor : Nat) (sizes : List Size := []) : Cost := ⟨kind, factor, sizes.map (·, 1)⟩
abbrev heads : List Size := [keys, queries]
abbrev halves : List Size := [scans, pairs]
/-- A stage, or the merge behind a group of four layers. -/
inductive Due | stage (s : Nat) | merge (g : Nat)
deriving DecidableEq
section
variable (a c i : Nat)
def long : Bool := 2 ≤ c
/-- With blockwise softmax some costs move to the merge. -/
def lag (k : Nat) : Due := if long c ∧ i % 4 = 0 ∧ 0 < i ∧ k = 2 then .merge (i / 4 - 1) else if long c ∧ i % 4 = 0 ∧ 0 < i ∧ k = 3 then .stage (i + 2)
  else if long c ∧ i % 4 = 3 ∧ k = 3 then .merge (i / 4) else .stage (i + k)
/-- **Activations**, in blocks of about 128 values a token. a weighs four heads, and c those with a causal mask. -/
def activations : List (Due × List Cost) := let far := long c; let late := 6 - i % 4
  [(.stage 1, if i = 0 then [whole stream 4 [width]] else []),
   (lag c i 1, [whole layer 4 [width], whole layer (if far then 8 else 4) heads, whole tiled 4 [width], whole tiled 4 [keys], whole mamba 4 [width], whole attention 4 [width], whole latent 4 [width], whole latent 8]),
   (lag c i 2, [whole layer 1 [parts, groups], whole routed 1 [neurons], whole tiled 1 [parts, groups], whole ranked 1 [chosen, neurons], whole mamba 2 halves, whole attention (if far then 16 else 4) heads, whole latent 1 [shared], whole latent 8]),
   (lag c i 3, [whole layer 4 [width], whole routed 4 [width], whole tiled 6 [keys], whole tiled 4 [width], whole ranked 4 [width], whole mamba 1 halves, whole mamba 4 [scans], whole latent 1 [neurons, chosen]]),
   (.stage (i + 2), [whole layer a heads, whole tiled a [keys]]),
   (.stage (i + if far ∧ i % 4 = 0 ∧ 0 < i then 2 else 3), [whole attention a heads]),
   (.stage (i + if far then late else 3), [whole layer (if far then 4 else 2) heads, whole layer 4 [keys]]),
   (.stage (i + if far then max late 4 else 4), [whole attention 4 heads, whole attention 4 [keys]]),
   (.merge (i / 4), if far then [whole causal 128 heads, whole attention 128 heads] else [])]
def checkpoints : List Cost := [whole stream 1 [width], whole layer 1 heads, whole tiled 1 [keys], whole mamba 1 [width], whole latent 2]
def rowStats : List Cost := let far := long c
  [whole layer (if far then 12 else 4) heads, whole layer 4, whole routed 8 [experts], whole routed 1, whole tiled 4 [keys], whole tiled 4, whole queryNorm 6 [keys], whole keyNorm 6 [keys], whole outNorm 2, whole downNorm 2, whole ranked 42,
   whole mamba 3 halves, whole mamba 4 [scans], whole mamba 2, whole attention (if far then 2 * c + 3 else 4) heads, whole attention 2, whole latent 3 [chosen], whole latent 6] ++ if far then [whole causal (4 * c - 4) heads] else []
end
/-- **Weights**, by lag: tiles of 2^24 cells for experts, 2^22 for dense neurons and 2^20 for the others. -/
def weights : List (List (Nat × Cost)) :=
  [[(2, ⟨routed, 1, [(width, 1), (experts, 1), (neurons, 8)]⟩), (2, ⟨routed, 2, [(width, 1), (experts, 1), (neurons, 4)]⟩), (2, ⟨ranked, 1, [(width, 8), (experts, 1), (neurons, 4)]⟩), (2, ⟨ranked, 2, [(width, 1), (experts, 1), (neurons, 16)]⟩),
    (2, ⟨fine, 5, [(experts, 16), (neurons, 2)]⟩), (3, ⟨fine, 1, [(bytes, 1), (experts, 8), (neurons, 1)]⟩), (2, ⟨coarse, 5, [(experts, 16), (neurons, 1)]⟩), (3, ⟨coarse, 3, [(bytes, 1), (experts, 16), (neurons, 1)]⟩)],
   [(2, whole layer 1 [parts, width]), (2, ⟨layer, 2, [(parts, 1), (width, 1), (groups, 32)]⟩), (1, whole downNorm 1 [parts, width]), (2, whole tiled 1 [parts, width]), (2, ⟨tiled, 2, [(parts, 1), (width, 1), (groups, 32)]⟩),
    (1, ⟨narrow, 1, [(width, 2), (pairs, 4)]⟩), (1, ⟨wide, 2, [(width, 2), (pairs, 4)]⟩), (1, whole latent 1 [width]), (2, whole latent 3 [width])],
   [(3, ⟨layer, 4, [(width, 4), (keys, 1), (queries, 1)]⟩), (3, ⟨layer, 6, [(width, 4), (keys, 1)]⟩), (2, ⟨routed, 1, [(experts, 4)]⟩), (2, ⟨outNorm, 1, [(width, 1), (keys, 4)]⟩), (3, ⟨tiled, 9, [(width, 4), (keys, 1)]⟩),
    (3, ⟨tiled, 1, [(width, 1), (keys, 4)]⟩), (1, ⟨ranked, 1, [(experts, 16)]⟩), (2, whole mamba 3 halves), (2, whole mamba 3 [scans]), (3, whole mamba 3 halves), (3, ⟨mamba, 3, [(scans, 1), (width, 8)]⟩),
    (1, ⟨attention, 1, [(width, 1), (keys, 4), (queries, 1)]⟩), (4, whole attention 2 [keys]), (4, ⟨attention, 3, [(width, 4), (keys, 1), (queries, 1)]⟩),
    (1, ⟨latent, 1, [(width, 4)]⟩), (1, ⟨latent, 2, [(width, 2)]⟩), (2, ⟨fine, 1, [(neurons, 8)]⟩), (2, ⟨coarse, 1, [(neurons, 4)]⟩)]]

variable (depth : Nat)
def dueAt (a c : Nat) (due : Due) : List (Nat × Cost) := (List.range depth).flatMap fun i => ((activations a c i).filter (·.1 = due)).flatMap fun q => q.2.map (i, ·)
/-- **The inequalities of one require line**, in a class of this greatest depth: 0 and the fields of activations, 1 and those of weights, or 2 and the most causal heads in four layers. Another list admits nothing at a depth above 0. -/
def lines : List Nat → List Line
  | [0, a, c, most, first, second, third, checks, stats, merge] =>
    ((List.range' 1 (depth + 5)).map fun s => ⟨dueAt depth a c (.stage s), if s ≤ depth then most else min most (if s = depth + 1 then first else if s = depth + 2 then second else third)⟩) ++
    ((List.range depth).map fun i => ⟨checkpoints.map (i, ·), checks⟩) ++ ((List.range depth).map fun i => ⟨(rowStats c).map (i, ·), stats⟩) ++
    (List.range ((depth + 3) / 4)).map fun g => ⟨dueAt depth a c (.merge g), merge⟩
  | [1, x, y, z, x', y', z'] => let last := (depth + 3) / 2
    (weights.zip [(x, x'), (y, y'), (z, z')]).flatMap fun (costs, most) => (List.range' 1 last).map fun p =>
      ⟨(List.range depth).flatMap fun i => (costs.filter fun q => max ((i + q.1) / 2) 1 = p).map (i, ·.2), if p = last then most.2 else most.1⟩
  | [2, most] => (List.range ((depth + 3) / 4)).map fun g => ⟨((List.range depth).filter (· / 4 = g)).flatMap fun i => [(i, whole causal 4 heads), (i, whole attention 4 heads)], most⟩
  | _ => [⟨(List.range depth).map (·, whole stream 1), 0⟩]
/-- **The sizes keep the budgets.** -/
def Keeps (bounds : List (List Nat)) (N : Counts) : Prop := ∀ l ∈ bounds.flatMap (lines depth), l.sum N ≤ l.most
instance (bounds N) : Decidable (Keeps depth bounds N) := by unfold Keeps; infer_instance

theorem lines_near {depth b} : ∀ l ∈ lines depth b, ∀ q ∈ l.costs, q.1 < depth := by
  unfold lines; split <;> simp +contextual only [dueAt, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.mem_range, List.mem_filter, List.forall_mem_cons, implies_true, and_self, List.not_mem_nil, false_imp_iff]
end KL.Budget
