-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRequire.lean: the requirements on sizes, their costs, and what meets them. -/
import Mathlib
import KL.DslRequire

namespace KL.Eval.Require
open Finset Dsl

/-! **Overview of the requirements on sizes.** Informally, bounds on single sizes admit networks that are too large to prove, so requirements bound totals or ask for causal layers. The costs are constants of the integer schemes, taken from how a proof stores its data: activation costs count groups of about $128$ values for each token, and the three weight costs count units of $2^{24}$, $2^{22}$ and $2^{20}$ weights. Requirements restrict the members of a spec and don't change what a member computes. They are evaluated on the written form of a network (`Network.written`). -/

/-! **Requirements.** A _requirement_ is a line `require` of a spec, which restricts a model. It has one of the four kinds `activations`, `weights`, `causal_heads` and `causal_layer`, with natural numbers and triples of them as fields. The field `merge` may be missing.
It is written as a constructor (`Dsl.Value`) with all fields in this order, a triple as a list and a missing `merge` as `none`. `causal_heads` has a first field `group`, which is $4$. -/
inductive Requirement
  | activations (head_weight causal_weight max : ℕ) (tail : Fin 3 → ℕ)
      (checkpoints row_scalars : ℕ) (merge : Option ℕ)
  | weights (pair last : Fin 3 → ℕ)
  | causal_heads (max : ℕ)
  | causal_layer (group : ℕ)
def Requirement.written : Requirement → Value :=
  let triple (x : Fin 3 → ℕ) :=
    Value.list [.int (x 0), .int (x 1), .int (x 2)]
  fun
  | .activations a c max tail checkpoints row_scalars merge =>
    .node "activations" [("head_weight", .int a),
      ("causal_weight", .int c), ("max", .int max),
      ("tail", triple tail), ("checkpoints", .int checkpoints),
      ("row_scalars", .int row_scalars),
      ("merge", merge.elim (.word "none") (.int ·))]
  | .weights pair last =>
    .node "weights" [("pair", triple pair), ("last", triple last)]
  | .causal_heads max =>
    .node "causal_heads" [("group", .int 4), ("max", .int max)]
  | .causal_layer group => .node "causal_layer" [("group", .int group)]

/-! **Components of layers.** A _component_ is a part of a layer that has a cost. There are eight kinds, each with its own natural numbers (`Require.components`): transformer layer, transformer experts, general layer, general normalization, general experts, Mamba2, hybrid attention and hybrid experts. -/
inductive Component
  | transformerLayer (k h p g causal : ℕ)
  | transformerMoE (e r : ℕ)
  | generalLayer (h p g headNorms outNorm : ℕ)
  | generalDownNorm (p : ℕ)
  | generalExperts (e r t : ℕ)
  | mamba (q o f : ℕ)
  | hybridAttention (k j : ℕ)
  | hybridMoE (e v t s b step : ℕ)

/-! **Fields of a written layer.** A written layer is a list of values. Its block of a given name is the first constructor of this name, or the word `none`. A _setting_ is a field (`Dsl.Value.field`), where a variable with a value (`Dsl.Value`) stands for this value, and a _size_ is the bound of a field (`Dsl.Value.most`), hence $0$ if the field is missing. The layer is _causal_ if the setting `mask` of its `Attention` is `causal`. Its number $T$ of _dense tiles_ is the sum of $\lfloor \text{hidden} / 128 \rfloor$ for `MLP` and for the field `shared` (the shared expert) of `MoE`, and of `dense_tiles` for `TiledMLP`, where both fields stand for their sizes. -/
def block (layer : List Value) (name : String) : Value :=
  (layer.find? (·.isNode name)).getD (.word "none")
def setting (x : Value) (key : String) : Value :=
  match x.field key with
  | .once _ value => value
  | value => value
def size (x : Value) (key : String) : ℕ := (x.field key).most
def isCausal (layer : List Value) : Bool :=
  (setting (block layer "Attention") "mask").isWord "causal"
def denseTiles (layer : List Value) : ℕ :=
  size (block layer "MLP") "hidden" / 128 +
    size ((block layer "MoE").field "shared") "hidden" / 128 +
    size (block layer "TiledMLP") "dense_tiles"

/-! **The components of a layer.** Take the name of a scheme (`Dsl.Scheme`), a written layer (`Require.block`), and numbers $p$ and $\text{step}$. Let $H$ and $K$ be the sizes `heads` and `kv_heads` of `Attention`, $E$ the size `experts` of `MoE`, $N$ the size `hidden` of its field `expert`, and $g = T / p$ for the number $T$ of dense tiles. Quotients round down, and a quotient by $0$ is $0$. A condition counts as $1$ if it holds and otherwise as $0$. Below, the name of a field stands for its setting if it is compared with a name, and otherwise for its size. The layer has the following components (`Require.Component`).
In int_transformer:

- With `Attention`: a transformer layer with $k = K / 4$, $h = k \cdot (H / K)$, $p$, $g$, and the condition $\text{causal}$ that the layer is causal.
- With `MoE`: transformer experts with $e = E / 32$ and $r = N / 128$.
In int_general:

- With `Attention`: a general layer with $h = K / 4$, $p$, $g$, the number $\text{headNorms}$ of `HeadNorm` among its `q_norm` and `k_norm`, and the condition $\text{outNorm}$ that its `out_norm` is `OutNorm`.
- If `out_norm` of `TiledMLP` is `OutNorm`: a general normalization with $p$.
- If $t = \text{top\_k}$ of `TiledMLP` isn't $0$: general experts with $e = \text{experts} / 8$ and $r = \text{expert\_tiles}$ of `TiledMLP`, and $t$.
In int_hybrid:

- With `Mamba2`: Mamba2 with $q = \text{groups}$, $o = \text{heads} / q / 2$, and $f = 1$, $2$ or $0$ for the precision `low`, `high` or another.
- With `Attention`: hybrid attention with $k = K$ and $j = H / K / 4$.
- With `MoE`: hybrid experts with $e = E / 8$, $v = N / \text{step}$, $t = \text{top\_k}$, $s = \text{hidden} / 256$ for the shared expert, the size $b = \text{bytes}$ of the expert's setting `up`, and $\text{step}$.
In other schemes there are none. -/
def components (numerics : Scheme) (layer : List Value) (p step : ℕ) :
    List Component :=
  let only (test : Bool) (c : Component) := if test then [c] else []
  let has name := layer.any (·.isNode name)
  let attention := block layer "Attention"
  let (H, K) := (size attention "heads", size attention "kv_heads")
  let moe := block layer "MoE"
  let (E, N) := (size moe "experts", size (moe.field "expert") "hidden")
  let g := denseTiles layer / p
  match numerics with
  | .transformer =>
    only (has "Attention") (.transformerLayer (K / 4) (K / 4 * (H / K)) p g
      (isCausal layer).toNat) ++
    only (has "MoE") (.transformerMoE (E / 32) (N / 128))
  | .general =>
    let mlp := block layer "TiledMLP"
    let count key name := ((setting attention key).isNode name).toNat
    only (has "Attention") (.generalLayer (K / 4) p g
      (count "q_norm" "HeadNorm" + count "k_norm" "HeadNorm")
      (count "out_norm" "OutNorm")) ++
    only ((setting mlp "out_norm").isNode "OutNorm") (.generalDownNorm p) ++
    only (size mlp "top_k" ≠ 0) (.generalExperts (size mlp "experts" / 8)
      (size mlp "expert_tiles") (size mlp "top_k"))
  | .hybrid =>
    let mamba := block layer "Mamba2"
    let q := size mamba "groups"
    let precision word := ((setting mamba "precision").isWord word).toNat
    only (has "Mamba2") (.mamba q (size mamba "heads" / q / 2)
      (precision "low" + 2 * precision "high")) ++
    only (has "Attention") (.hybridAttention K (H / K / 4)) ++
    only (has "MoE") (.hybridMoE (E / 8) (N / step) (size moe "top_k")
      (size (moe.field "shared") "hidden" / 256)
      (size (setting (moe.field "expert") "up") "bytes") step)
  | _ => []

/-! **Accounts.** An _account_ is a _stage_ or a _merge_, each with a number. Numbers $c$, $i$ (a layer) and $l$ (the _lag_) give the account $\operatorname{lag}(l)$. It is stage $i + l$, with three exceptions if $c \ge 2$:

- merge $i / 4 - 1$ if $4 \mid i$, $i > 0$ and $l = 2$;
- stage $i + 2$ if $4 \mid i$, $i > 0$ and $l = 3$;
- merge $\lfloor i / 4 \rfloor$ if $i \bmod 4 = 3$ and $l = 3$. -/
inductive Account | stage (s : ℕ) | merge (u : ℕ)
  deriving DecidableEq
def lag (c i l : ℕ) : Account :=
  if 2 ≤ c ∧ i % 4 = 0 ∧ 0 < i ∧ l = 2 then .merge (i / 4 - 1)
  else if 2 ≤ c ∧ i % 4 = 0 ∧ 0 < i ∧ l = 3 then .stage (i + 2)
  else if 2 ≤ c ∧ i % 4 = 3 ∧ l = 3 then .merge (i / 4)
  else .stage (i + l)

/-! **Activation costs.** Take numbers $a$, $c$ and $w$, and a layer $i$. The _activation costs_ of a component (`Require.Component`) are the listed pairs of an account (`Require.Account`) and a cost, with $\operatorname{lag}$ taken at $c$ and $i$. Of two alternatives, the first holds if $c < 2$. -/
def Component.activations (a c w i : ℕ) :
    Component → List (Account × ℕ) :=
  let either (x y : ℕ) := if c < 2 then x else y
  let lag := lag c i
  fun
  | .transformerLayer k h p g causal =>
    [(lag 1, 4 * w + either 4 8 * h), (lag 2, p * g), (lag 3, 4 * w),
     (.stage (i + 2), a * h),
     (.stage (i + either 3 (6 - i % 4)), either 2 4 * h + 4 * k),
     (.merge (i / 4), either 0 128 * causal * h)]
  | .transformerMoE _ r => [(lag 2, r), (lag 3, 4 * w)]
  | .generalLayer h p g _ _ =>
    [(lag 1, 4 * w + 4 * h), (lag 2, p * g), (lag 3, 4 * w + 6 * h),
     (.stage (i + 2), a * h)]
  | .generalDownNorm _ => []
  | .generalExperts _ r t => [(lag 2, t * r), (lag 3, 4 * w)]
  | .mamba q o _ =>
    [(lag 1, 4 * w), (lag 2, 2 * q * o), (lag 3, q * o + 4 * q)]
  | .hybridAttention k j =>
    [(lag 1, 4 * w), (lag 2, either 4 16 * k * j),
     (.stage (i + either 3 (if i % 4 = 0 ∧ 0 < i then 2 else 3)),
       a * k * j),
     (.stage (i + either 4 (max (6 - i % 4) 4)), 4 * k * j + 4 * k),
     (.merge (i / 4), either 0 128 * k * j)]
  | .hybridMoE _ v t s .. =>
    [(lag 1, 4 * w + 8), (lag 2, s + 8), (lag 3, v * t)]

/-! **Costs of checkpoints, row scalars and causal heads.** For a number $w$, the _checkpoint cost_ of a component (`Require.Component`) is $h$ for a transformer or general layer, $w$ for Mamba2, $2$ for hybrid experts, and otherwise $0$.
For a number $c$, the _row scalars cost_ is as listed. Of two alternatives, the first holds if $c < 2$.
The number of _causal heads_ is $4\, \text{causal} \cdot h$ for a transformer layer, $4 k j$ for hybrid attention whatever its mask, and otherwise $0$. -/
def Component.checkpoints (w : ℕ) : Component → ℕ
  | .transformerLayer _ h .. | .generalLayer h .. => h
  | .mamba .. => w
  | .hybridMoE .. => 2
  | _ => 0
def Component.rowScalars (c : ℕ) : Component → ℕ :=
  let either (x y : ℕ) := if c < 2 then x else y
  fun
  | .transformerLayer _ h _ _ causal =>
    either 4 (12 + (4 * c - 4) * causal) * h + 4
  | .transformerMoE e _ => 8 * e + 1
  | .generalLayer h _ _ headNorms outNorm =>
    (4 + 6 * headNorms) * h + 4 + 2 * outNorm
  | .generalDownNorm _ => 2
  | .generalExperts .. => 42
  | .mamba q o _ => 3 * q * o + 4 * q + 2
  | .hybridAttention k j => either 4 (2 * c + 3) * k * j + 2
  | .hybridMoE _ _ t .. => 3 * t + 6
def Component.causalHeads : Component → ℕ
  | .transformerLayer _ h _ _ causal => 4 * causal * h
  | .hybridAttention k j => 4 * k * j
  | _ => 0

/-! **Weight costs.** For a number $w$, the _weight costs_ of a component (`Require.Component`) at a lag $l \in \mathbb{N}$ are the listed triple, and $(0, 0, 0)$ if none is listed. -/
def Component.weights (w : ℕ) : Component → (l : ℕ) → Fin 3 → ℕ
  -- x ⌈/⌉ d is the quotient, rounded up
  | .transformerLayer _ _ p g _, 2 => ![0, p * w * (1 + 2 * (g ⌈/⌉ 32)), 0]
  | .transformerLayer k h .., 3 => ![0, 0, (w ⌈/⌉ 4) * (4 * h + 6 * k)]
  | .transformerMoE e r, 2 =>
    ![w * e * (r ⌈/⌉ 8 + 2 * (r ⌈/⌉ 4)), 0, e ⌈/⌉ 4]
  | .generalLayer h p g _ outNorm, 2 =>
    ![0, p * w * (1 + 2 * (g ⌈/⌉ 32)), outNorm * w * (h ⌈/⌉ 4)]
  | .generalLayer h .., 3 => ![0, 0, 9 * (w ⌈/⌉ 4) * h + w * (h ⌈/⌉ 4)]
  | .generalDownNorm p, 1 => ![0, p * w, 0]
  | .generalExperts e .., 1 => ![0, 0, e ⌈/⌉ 16]
  | .generalExperts e r _, 2 =>
    ![e * ((w ⌈/⌉ 8) * (r ⌈/⌉ 4) + 2 * w * (r ⌈/⌉ 16)), 0, 0]
  | .mamba _ o f, 1 => ![0, f * (w ⌈/⌉ 2) * (o ⌈/⌉ 4), 0]
  | .mamba q o _, 2 => ![0, 0, 3 * q * o + 3 * q]
  | .mamba q o _, 3 => ![0, 0, 3 * q * o + 3 * q * (w ⌈/⌉ 8)]
  | .hybridAttention k j, 1 => ![0, 0, w * (k ⌈/⌉ 4) * j]
  | .hybridAttention k j, 4 => ![0, 0, 2 * k + 3 * (w ⌈/⌉ 4) * k * j]
  | .hybridMoE .., 1 => ![0, w, w ⌈/⌉ 4 + 2 * (w ⌈/⌉ 2)]
  | .hybridMoE e v _ _ _ step, 2 =>
    if step = 256 then ![5 * (e ⌈/⌉ 16) * (v ⌈/⌉ 2), 3 * w, v ⌈/⌉ 8]
    else ![5 * (e ⌈/⌉ 16) * v, 3 * w, v ⌈/⌉ 4]
  | .hybridMoE e v _ _ b step, 3 =>
    if step = 256 then ![b * (e ⌈/⌉ 8) * v, 0, 0]
    else ![3 * b * (e ⌈/⌉ 16) * v, 0, 0]
  | _, _ => 0

/-! **Satisfied requirements.** Take a model block $M$ (`Dsl.Model`), numbers $\Lambda$ and $\text{step}$, and a number $p_i$ for each $i$. Let $w = \lfloor d / 512 \rfloor$ for the bound $d$ (`Dsl.Value.most`) of `d_model`. Layer $i$ is the list of its residual blocks in $M$ (`Dsl.Model.field`), which is empty past the end of a list of layers. A cost of layer $i$ is the sum over its components in the scheme of $M$, at $p_i$ and $\text{step}$ (`Require.components`). A requirement (`Require.Requirement`) _holds_ as follows.
For `activations`, let $a$ be `head_weight` and $c$ be `causal_weight`. Let $A$ map an account to the sum of the activation costs in it of all layers $i < \Lambda$ at $a$, $c$ and $w$ (`Require.Component.activations`), with $4 w$ more at stage $1$ if $\Lambda > 0$.

- $A$ is at most `max` at all stages. It is at most the three entries of `tail` at stage $\Lambda + 1$, at stage $\Lambda + 2$, and at all later stages, in this order.
- $A$ is at most `merge` at all merges, where a missing field counts as $0$.
- For each $i < \Lambda$, the sum of $w$ and the checkpoint cost of layer $i$ at $w$ is at most `checkpoints`, and its row scalars cost at $c$ is at most `row_scalars` (`Require.Component.checkpoints`).
For `weights`, let $P = \lfloor (\Lambda + 3) / 2 \rfloor$. For each $u$ with $1 \le u \le P$, add the weight costs of layer $i$ at $w$ and lag $l$ (`Require.Component.weights`) over all $i < \Lambda$ and $1 \le l \le 4$ with $\max(\lfloor (i + l) / 2 \rfloor, 1) = u$. Entry by entry, the sum is at most `last` if $u = P$, and otherwise at most `pair`.
For `causal_heads`, the layers $i < \Lambda$ with $\lfloor i / 4 \rfloor = u$ have at most `max` causal heads in total, for each $u$. For `causal_layer`, let $L$ be the greatest depth of $M$ and $G$ the field `group`. For each $u < \lfloor L / G \rfloor$, at least one of the layers $G u, \dots, G u + G - 1$ is causal (`Require.block`). A quotient by $0$ is $0$. -/
def Requirement.Holds (M : Model) (Λ step : ℕ) (p : ℕ → ℕ) :
    Requirement → Prop :=
  let w := M.width.most / 512
  let cost (i : ℕ) (f : Component → ℕ) :=
    ((components M.scheme (M.blocks i) (p i) step).map f).sum
  fun
  | .activations a c bound tail checkpoints row_scalars merge =>
    let A (x : Account) := ∑ i ∈ range Λ,
      ((if i = 0 ∧ x = .stage 1 then 4 * w else 0) + cost i fun z =>
        ((z.activations a c w i).map fun (account, amount) =>
          if account = x then amount else 0).sum)
    (∀ s, A (.stage s) ≤ bound) ∧
    A (.stage (Λ + 1)) ≤ tail 0 ∧ A (.stage (Λ + 2)) ≤ tail 1 ∧
    (∀ s ≥ Λ + 3, A (.stage s) ≤ tail 2) ∧
    (∀ u, A (.merge u) ≤ merge.getD 0) ∧
    ∀ i < Λ, w + cost i (·.checkpoints w) ≤ checkpoints ∧
      cost i (·.rowScalars c) ≤ row_scalars
  | .weights pair last =>
    let P := (Λ + 3) / 2
    ∀ u ∈ Icc 1 P, ∀ m, ∑ i ∈ range Λ,
      ∑ l ∈ Icc 1 4 with max ((i + l) / 2) 1 = u, cost i (·.weights w l m) ≤
        if u = P then last m else pair m
  | .causal_heads bound =>
    ∀ u, ∑ i ∈ range Λ with i / 4 = u, cost i (·.causalHeads) ≤ bound
  | .causal_layer group =>
    ∀ u < M.depth / group, ∃ j < group, isCausal (M.blocks (group * u + j))

/-! **The step of expert sizes.** Take all constructors `MoE` within the layers (`Dsl.Value.parts`) of the int_hybrid model blocks of a spec (`Dsl.Spec`). The _step_ is $384$ if there is one, and for each the field `hidden` of its field `expert` is an integer divisible by $384$ and not by $256$. Otherwise it is $256$. -/
def expertStep (spec : Spec) : ℕ :=
  let values := (spec.families.filter (·.scheme = .hybrid)).flatMap fun F =>
    (F.layers.parts.filter (·.isNode "MoE")).map fun moe =>
      (moe.field "expert").field "hidden"
  if values ≠ [] ∧ ∀ x ∈ values, x matches .int _ ∧
    ¬256 ∣ x.integer ∧ 384 ∣ x.integer then 384 else 256

/-! **Meeting the requirements on sizes.** Take a spec of greatest depth $\Lambda$ (`Dsl.Spec.depth`) and model blocks $M$ and $F$. Then $M$ _meets the requirements_ of $F$ and the spec if the lines `require` of $F$, followed by those of the spec, are the written forms of requirements (`Require.Requirement`), and there are numbers $p_i$ with the following properties.

- Each requirement holds for $M$ (`Require.Requirement.Holds`) at $\Lambda$, the step of the spec (`Require.expertStep`) and the $p_i$.
- If some requirement isn't of kind `causal_layer` and the scheme of $M$ isn't int_hybrid, then for each $i < \Lambda$, $1 \le p_i \le 4$ and layer $i$ of $M$ has $p_i g$ dense tiles for some $g \le 64$ (`Require.block`). -/
def Meets (M : Model) (spec : Spec) (F : Model) : Prop :=
  ∃ (requirements : List Requirement) (p : ℕ → ℕ),
    F.requires ++ spec.requires = requirements.map (·.written) ∧
    ∀ x ∈ requirements, x.Holds M spec.depth (expertStep spec) p ∧
      (x matches .causal_layer _ ∨ M.scheme = .hybrid ∨ ∀ i < spec.depth,
        p i ∈ Icc 1 4 ∧ ∃ g ≤ 64, denseTiles (M.blocks i) = p i * g)

end KL.Eval.Require
