-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format of a class: switches fit together, sizes keep the spec's bounds, and each family's words and weights keep theirs
(functions/menu/FUNCTION.md; spec/semantics/class.md). -/
import Protocol.Hiding.GeneralFormat
import Protocol.Hiding.HybridFormat
import Protocol.Hiding.Far.Format
import Protocol.Hiding.Integer
import Protocol.Hiding.Broad
import Protocol.Hiding.Schedule
import KL.MenuBudget
namespace Readable.Menu
open List Model Format Scope
open KL.Menu (Depth)
variable [M : Outline] [Reach] [Depth] [B : Hybrid.Bounds] (weight : String → Atom)

def _root_.Readable.Model.Shape.key (x : Shape) : String := (backwards x.name).head!
/-- A layer of an integer family. Words of neurons go by groups. -/
def scope (A : Axles) (i : ℕ) (declared : List Shape) (dense routed : Axes) (more : List (List String × Axes) := []) :
    Scope :=
  let heads := A.query :: A.heads
  let axes := more ++ [(keys! "o q_reach q_length", heads), (keys! "k_reach k_length", A.heads),
    (["q"], heads ++ coordinate), (["k"], A.heads ++ coordinate)]
  let axesOf (key : String) := let plain := without "routed_" key; let groups := if plain = key then dense.take 2 else routed
    if plain = "silu" then groups ++ [three, plane]
    else if plain ∈ keys! "times counts gates grain half_silu farthest curve loudness peaks" then groups
    else ((axes.find? (key ∈ ·.1)).map (·.2)).getD []
  ⟨s!"layer{i}", A.family, s!"layer{i}/{A.family}/block", axesOf, declared.map fun x => (x.key, weight x.name), A.queries,
    axes.flatMap (·.2) ++ dense ++ routed, 32 * allSpans.size⟩
def general (i : ℕ) : P Scope := do
  let A ← Broad.axles; let H := A.heads
  return scope weight A i (← Broad.declared i) (← Broad.dense s!"layer{i}") ((← Broad.routed).take 1)
    [(keys! "o q_squared k_squared q_most k_most", H), (["join"], H ++ [axis "partner" 2]),
      (keys! "q_weights k_weights q_least k_least", A.keys),
      (keys! "q_together k_together", H ++ H.map fun a => { a with name := "other_" ++ a.name }), (["pick"], [Broad.angles]),
      (["far"], [axis "spans_apart" allSpans.size, axis "keys_apart" 64]), (keys! "bias bonus", share :: A.experts),
      (["rule"], [axis "eight" 8, Broad.rank]), (["largest"], [Broad.rank])]
def start (family : String) : Scope := { place := "start", family, switch := s!"start/{family}/family", longest := 0 }
def turned (family : String) (axes : Axes) : P Tensor := do
  let cos ← fitted s!"model/{family}/cos" axes; let sin ← fitted s!"model/{family}/sin" axes; pure (cos * cos + sin * sin)
def pairs := axis "head2" 2 :: coordinate
def superEnds (width : Tensor) : G Unit := do
  (start "super").holds ((← fitted "model/super/start_count" []) - width)
  (start "super").atMost (4 ^ 10) (← fitted "model/super/group_epsilon" []) 41
  notNegative (B.pick.size - (← entries [B.pick])) B.pick.size
def wideEnds (wide : Tensor) : G Unit := do
  let inner := channels.tail.dropLast; let last ← fitted "model/wide/last" (channels.take 1)
  (start "wide").holds (everything (last * ↑(← marking inner (· + 1 = volume inner))) - 1)
  (start "wide").atMost (← turned "wide" (Broad.angles :: allSpans :: pos :: pairs)) ((← stretch) * (← stretch)) 28
  (start "wide").outerNorm (embedded * wide) 1 40
/-- The model's own words, the angles, the first norms, and the ends. No logit comes within the noise of an unused token's. -/
def ends : G Unit := do
  let width ← entries channels; let wide ← wide; let half ← halfRoot; let turn ← fitted "model/turn" []
  let cap ← fitted "model/head_cap" []; let gain ← fitted "model/gain" []
  notNegative (wide * wide - width) (2 ^ 16); notNegative (4 * (half + 1) * (half + 1) - 1 - width) (2 ^ 16)
  (start "ints").atMost (← turned "ints" (allSpans :: pos :: coordinate)) (turn * turn) 28
  angles "ints" [] coordinate allSpans; angles "wide" [Broad.angles] pairs allSpans
  (start "ints").norm "outer" (embedded * wide) (4 * outerLength) 29 17
  if Depth.far then (start "ints").warmth
  superEnds width
  let lines := weight "head/lines"; let unused := weight "head/unused"
  inRange (weight "embedding/lines"); inRange lines; inRange unused
  Format.rule (Tensor.fix unused unused.axes 0)
  notNegative (cap * (1 - unused) - (lines * lines : Tensor).summed (← headInputs)) (2 ^ 44)
  unless Depth.far do wideEnds wide
  let length := (outerLength / 4 : ℕ) + wide + 1; let on (family : String) := isOn (start family).switch
  let squares := (← on "ints") * 4096 * length * length + (← on "super") * 2270 ^ 2 * width +
    (if Depth.far then 0 else 4096) * ((← on "wide") * (length * length + 32 * 1024 ^ 2))
  let most : ℕ := 4096 * (2 ^ 31 - 33 * 2 ^ 21) ^ 2
  notNegative (most - gain * gain * cap * squares) most

/-- By family, kinds with those of which they have just one. -/
def parts : List (String × List (String × List String)) :=
  [("ints", ("block", ["plain", "experts"]) :: if Depth.far then [("block", ["near", "far"])] else []),
    ("super", [("layer", ["state_space", "through"]), ("state_space", ["narrow", "wide"]),
    ("layer", ["attention", "experts"]), ("experts", ["two_bytes", "three_bytes"])]), ("wide", [("block", ["plain", "experts"])])]
/-- Switches that are on only with another. -/
def within : List (String × String) := (range layers).flatMap fun i => (parts ++ [("wide", [("block", normed)])]).flatMap
  fun (family, l) => l.flatMap fun (whole, own) => own.map fun part =>
    (s!"layer{i}/{family}/{part}", s!"layer{i}/{family}/{whole}")
/-- A block is of the model's family and has its parts. Live kinds aren't empty. -/
def fitTogether (layer family : String) (parts : List (String × List String)) (needed : List (String × Axes)) : G Unit := do
  let on (kind : String) := isOn s!"{layer}/{family}/{kind}"
  holds ((← on parts.head!.1) * (1 - (← isOn (start family).switch)))
  for (whole, own) in parts do holds ((← on whole) - added (← own.mapM (on ·)))
  for (kind, axes) in needed do for a in axes.filter (·.masks ≠ []) do holds ((← on kind) * (1 - (← begun a)))
/-- One family is on. Each layer is a block of it or, from some layer past the first on, an identity. -/
def switches : G Unit := do
  let families := parts.map (·.1); let byte := (← headInputs).head!; let d := channels.head!
  holds (added (← families.mapM (isOn <| start · |>.switch)) - 1)
  if Depth.far then (start "wide").off ["family"]
  holds (1 - (← begun d))
  holds ((← liveOn byte) - added (← families.mapM fun family =>
    return (← isOn (start family).switch) * ↑(← marking (bare [byte]) fun i => i = 0 ∨ family = "super")))
  let skipped (i : ℕ) : P Tensor := if i < layers then isOn s!"layer{i}/all/identity" else pure 1
  holds (← skipped 0)
  let A ← Integer.axles; let W ← Broad.axles
  for i in range layers do
    let layer := s!"layer{i}"; let on (family kind : String) := isOn s!"{layer}/{family}/{kind}"
    holds ((← skipped i) + added (← parts.mapM fun (family, l) => on family l.head!.1) - 1)
    holds ((← skipped i) * (1 - (← skipped (i + 1))))
    let needed := [[("block", d :: A.queries ++ (← Integer.dense layer)), ("experts", A.experts ++ (← Integer.routed))],
      [("layer", [d]), ("state_space", Hybrid.mixerHeads), ("attention", Hybrid.queries),
        ("experts", [B.pick, B.expert, B.neuron] ++ B.shared)],
      [("block", d :: W.heads ++ (← Broad.dense layer)), ("experts", W.experts ++ (← Broad.routed) ++ [← Broad.chosen layer])]]
    let x ← general weight i
    for ((family, l), needed) in parts.zip needed do
      fitTogether layer family l needed
      if family = "super" then Hybrid.switches layer Depth.far
      if family = "wide" then if Depth.far then x.off ("block" :: "plain" :: "experts" :: normed) else x.generalSwitches
  if Depth.far then farLayers

/-- The mask of this name, in runs of n entries. -/
def maskNamed (name : String) (n := 1) : P Axis := do
  let some (_, bound) := (← parameters).words.lookup ("mask/" ++ name) | throw s!"no mask {name}"
  let m ← newMask name bound; let m := if n > 1 then m.coarser n else m
  pure { axis s!"all{m.bound}" m.bound with masks := [m] }
/-- An entry of a mask, its total, or a single word. -/
def lineWord (x : String) : P Tensor := match cutAt ['@'] x with
  | [name, i] => do
    let a ← maskNamed (without "mask/" name); let i := (numberIn i).get!
    require (name.startsWith "mask/" ∧ i < a.size) x; return (← liveOn a).fix (bare [a]) i
  | _ => do
    require (x.toList.getLast? ≠ '+' ∧ !x.startsWith "model/spec") x
    if x.startsWith "mask/" then entries [← maskNamed (without "mask/" x)] else
      require ((backwards x).head! ≠ if Depth.far then "still" else "heats") x; fitted x []
/-- n times words. !x is 1 - x. -/
def lineProduct (n : ℕ) (l : List String) : P Tensor := l.foldlM (init := n) fun x y => do
  let a ← lineWord (without "!" y); pure (x * if y.startsWith "!" then 1 - a else a)
/-- The spec's lines (KL.Narrow.Line): a product of words is 0, or at most a number where others are 1. -/
def narrowing : G Unit := do
  let parts (mark x) := (cutAt [mark] x).filter (· ≠ "")
  for line in parts ';' Depth.lines do
    let [kind, gate, rest] := cutAt ['[', ']'] line | throw line
    let gate ← lineProduct 1 (parts '~' gate)
    if kind = "off~" then holds gate; continue
    let [most, size] := parts '~' rest | throw line
    let most := (numberIn most).get!; let size := cutAt ['*'] size
    require (kind = "most~" ∧ 0 < most) line
    notNegative (gate * (most - (← lineProduct (numberIn size.head!).get! size.tail))) most
/-- The require lines (KL.Budget): costs of live blocks add up to at most a budget. -/
def budgets : G Unit := do
  let all : List KL.Budget.Line := (Depth.budgets.flatMap (KL.Budget.lines layers)).map fun l =>
    { l with costs := l.costs.filter fun q =>
      q.2.kind ≠ (if Depth.grain = 256 then .coarse else .fine) ∧ (KL.Menu.ofWide q.2.kind → Depth.broad) }
  for l in (all.filter (·.costs ≠ [])).eraseDups do
    let costs ← l.costs.mapM fun (i, x) => do
      let name (own : Bool) (key : String) := (if own then s!"layer{i}/" else "") ++ without "mask/" key ++
        if key ∈ ["mask/routed0", "mask/s0"] then "_groups" else ""
      let sizes := x.sizes.map fun (s, n) => (name.uncurry (KL.Menu.maskKey x.kind s), n)
      let masks := if x.kind = .stream then sizes else (name true (KL.Menu.switchKey x.kind), 1) :: sizes
      return (x.factor : Tensor) * (← entries (← masks.mapM fun (name, n) => maskNamed name n))
    notNegative (l.most - added costs) l.most

/-- **The format of a class.** -/
def format : G Unit := do
  ends weight
  for i in range layers do
    let layer := s!"layer{i}"
    let x := scope weight (← Integer.axles) i (← Integer.declared i) (← Integer.dense layer) ((← Integer.routed).take 2)
    x.integer; if Depth.far then x.heat
    Hybrid.format layer ((← (Hybrid.declared i).run' {}).map fun x => (x.key, weight x.name, x.columns.length))
    let x ← general weight i
    if Depth.far then x.weights.forM (inRange ·.2) else x.general (← Broad.dense layer)
  switches weight; narrowing; budgets
end Readable.Menu
