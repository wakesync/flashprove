-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalCore.lean: schemes, networks, runs and instances of a model block. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslValue
import KL.EvalKit

namespace KL.Eval
open Dsl (Value Model)

/-! **Pairs with named parts.** A _marked_ element of a set comes with a saturation bit (`Scheme`), a _named_ value (`Dsl.Value`) with the name of a field, and a _numbered_ item with its position in a list, from $0$. -/
abbrev Marked (α : Type) : Type := α × Bool
abbrev Marked.value {α : Type} (x : Marked α) : α := Prod.fst x
abbrev Marked.saturated {α : Type} (x : Marked α) : Bool := Prod.snd x
abbrev Named : Type := String × Value
abbrev Named.name (x : Named) : String := Prod.fst x
abbrev Named.value (x : Named) : Value := Prod.snd x
abbrev Numbered (α : Type) : Type := α × ℕ
abbrev Numbered.item {α : Type} (x : Numbered α) : α := Prod.fst x
abbrev Numbered.index {α : Type} (x : Numbered α) : ℕ := Prod.snd x
abbrev numbered {α : Type} (l : List α) : List (Numbered α) := l.zipIdx

/-! **Quantization schemes.** A _quantization scheme_ consists of number types and one rule for each construct of a network.

It has a name, the value of `numerics` (`Dsl.Scheme`), and four sets. _Residual blocks_ and _ends_ hold sizes, numbers and weights; the ends stand for the embedding, the final normalization and the head. At each position, a _stream_ passes from block to block, and a normalization turns streams into _inputs_. The ends give the number of tokens, the _context_ (the greatest length of a text) and the number of channels.
Given the ends, four maps act on vectors (`Vec`) with an entry for each position: the embedding, the normalization ahead of a residual block, the block, and the final normalization. The embedding maps tokens to streams. A block maps inputs to the next streams, residual sum included. The block and the final normalization also give a _saturation bit_ for each position (`Marked`). The final normalization reads one more bit, which says whether the network reaches the greatest depth (`Network.run`). Given the ends, an input has an integer logit for each token. It has a rational _activation_ for each channel. The ends say which tokens are _unused_.
Ends and residual blocks have a _written form_ in the spec language (`Dsl.Value`). The ends give named fields of the model. A residual block gives a value, and its own values for some fields of the model. -/
structure Scheme where
  numerics : Dsl.Scheme
  (Ends Block Stream Input : Type)
  (vocab context d_model : Ends → ℕ)
  embed : Ends → (tokens : Vec ℕ) → Vec Stream
  norm : Ends → Block → Vec Stream → Vec Input
  apply : Ends → Block → Vec Input → Vec (Marked Stream)
  finalNorm :
    Ends → (at_max_depth : Bool) → Vec Stream → Vec (Marked Input)
  logits : Ends → Input → Vec ℤ
  activation : Input → Vec ℚ
  unused : Ends → (token : ℕ) → Bool
  endFields : Ends → List Named
  written : Block → Value
  modelFields : Block → List Named

/-! **Networks.** A _network_ in a quantization scheme (`Scheme`) has ends and a list of _layers_, which are lists of residual blocks. Its _depth_ is the number of layers. -/
structure Network (S : Scheme) where
  ends : S.Ends
  layers : List (List S.Block)

/-! **Runs.** A _text_ is a list of tokens. A _run_ is all that constraints read of a network: the number $\text{vocab}$ of tokens, the context, the depth, the number of channels, a number $\text{level\_bits}$ that scales probes, and the unused tokens. For each text it also has the logits, the activations at each layer $i \in \mathbb{N}$, and a saturation bit. -/
structure Run where
  (vocab context depth d_model : ℕ)
  level_bits : ℕ
  logits : (text : List ℕ) → Vec ℤ
  activation : (text : List ℕ) → (tap : ℕ) → Vec ℚ
  saturated : (text : List ℕ) → Bool
  unused : (token : ℕ) → Bool

/-! **Application of a residual block.** Take a network (`Network`), and a stream and a saturation bit at each position. A residual block $b$ replaces the streams by its value on their normalization ahead of $b$. A bit is $1$ afterwards if it was $1$ or $b$ saturates there. -/
def Network.step {S : Scheme} (N : Network S) (s : Vec (Marked S.Stream))
    (b : S.Block) : Vec (Marked S.Stream) :=
  let x := S.norm N.ends b (vec s.size fun t => (s t).value)
  let y := S.apply N.ends b x
  vec s.size fun t => ((y t).value, (s t).saturated || (y t).saturated)

/-! **Streams after the first layers.** The _streams after $i$ layers_ start from the embedding of the text, with all saturation bits $0$. The residual blocks of the first $i$ layers, or of all if there are fewer, are applied in order (`Network.step`). Past its end, a text has the token $0$. -/
def Network.streams {S : Scheme} (N : Network S) (text : List ℕ) (i : ℕ) :
    Vec (Marked S.Stream) :=
  let first := S.embed N.ends (vec text.length (text.getD · 0))
  let saturated := false
  (N.layers.take i).flatten.foldl N.step
    (vec text.length fun t => (first t, saturated))

/-! **Layer inputs.** Take the streams after $i$ layers (`Network.streams`) and the last position of the text, or position $0$ if it is empty. The _input of layer $i$_ is the normalization ahead of its first residual block, with the saturation bit of the streams, both at this position. If there is no such block, it is the final normalization of these streams, whose saturation bit counts as well. The final normalization is told whether the depth is at least the greatest depth $\Lambda$ (`Network.run`). -/
def Network.tap {S : Scheme} (N : Network S) (max_depth : ℕ) (text : List ℕ)
    (i : ℕ) : Marked S.Input :=
  let s := N.streams text i
  let x := vec s.size fun t => (s t).value
  let t := text.length - 1
  match N.layers[i]?.bind (·.head?) with
  | some b => (S.norm N.ends b x t, (s t).saturated)
  | none =>
    let y := S.finalNorm N.ends (max_depth ≤ N.layers.length) x t
    (y.value, (s t).saturated || y.saturated)

/-! **The run of a network.** A network (`Network`) of depth $L$ and a number $\Lambda$, the _greatest depth_, give a run (`Run`) of depth $L$. Its other sizes and its unused tokens are those of the ends. On a text, the activations at layer $i$ are those of the input of layer $i$ (`Network.tap`). The logits and the saturation bit are those of the input of layer $L$, which is the final normalization. The number $\text{level\_bits}$ is $32$ in bf16 and otherwise $0$. -/
def Network.run {S : Scheme} (N : Network S) (max_depth : ℕ) : Run where
  vocab := S.vocab N.ends
  context := S.context N.ends
  depth := N.layers.length
  d_model := S.d_model N.ends
  level_bits := if S.numerics = .bf16 then 32 else 0
  logits text :=
    S.logits N.ends (N.tap max_depth text N.layers.length).value
  activation text i := S.activation (N.tap max_depth text i).value
  saturated text := (N.tap max_depth text N.layers.length).saturated
  unused := S.unused N.ends

/-! **Constant arrays.** A value is _constantly $n$_ if it is the integer $n$, or a list of values that are constantly $n$. The empty list is constantly $n$ for all $n$. -/
def IsConstant (n : ℤ) (v : Value) : Prop :=
  ∀ x ∈ v.parts, x = .int n ∨ x matches .list _

/-! **Admitted values.** Let $\sigma$ assign a value to each name. A value of the spec language (`Dsl.Value`) _admits_ a value $v$ at $\sigma$ in the following cases, and in no other.

An integer $n$ admits $v$ if $v$ is constantly $n$ (`IsConstant`). Another atom admits itself alone. A constructor admits a constructor of the same name field by field, and a list admits a list item by item.
The mark `private` admits the word `all` and each value that is neither a constructor nor a word. An automaton with its number of states admits itself alone. Bounds with a step admit $v$ if $v$ is constantly $n$, for a multiple $n \in \mathbb{N}$ of the step within the bounds.
A variable $x$ with bounds and a step does so just for $n = \sigma(x)$. A variable $x$ with a value admits $\sigma(x)$ alone, if its value does. A choice admits what one of its sides admits.
Lists have the same length, and fields have the same names in the same order. -/
mutual
def Admits (σ : String → Value) : (spec v : Value) → Prop
  | .atom (.int n), v => IsConstant n v
  | .atom a, v => v = .atom a
  | .node name fields, v => ∃ own, v = .node name own ∧ FieldsAdmit σ fields own
  | .list items, v => ∃ own, v = .list own ∧ ItemsAdmit σ items own
  | .secret, v => v = .word "all" ∨ ¬(v matches .node .. | .word _)
  | .automaton id states, v => v = .automaton id states
  | .upTo low high step, v =>
    ∃ n : ℕ, IsConstant n v ∧ low ≤ n ∧ n ≤ high ∧ step ∣ n
  | .size name low high step, v =>
    ∃ n : ℕ, σ name = .int n ∧ IsConstant n v ∧
      low ≤ n ∧ n ≤ high ∧ step ∣ n
  | .once name body, v => v = σ name ∧ Admits σ body v
  | .choice first second, v => Admits σ first v ∨ Admits σ second v
  | _, _ => False
def ItemsAdmit (σ : String → Value) : List Value → List Value → Prop
  | [], own => own = []
  | x :: items, own => ∃ v rest, own = v :: rest ∧
    Admits σ x v ∧ ItemsAdmit σ items rest
def FieldsAdmit (σ : String → Value) :
    List (String × Value) → List (String × Value) → Prop
  | [], own => own = []
  | (key, x) :: fields, own => ∃ v rest, own = (key, v) :: rest ∧
    Admits σ x v ∧ FieldsAdmit σ fields rest
end

/-! **Admitted layers.** Let $\sigma$ assign a value to each name. A value _admits a list of layers_ $v_0, \dots, v_{L-1}$ at $\sigma$ in the following cases, and in no other. Here $x^{(i)}$ is the value $x$ in layer $i$ (`Dsl.Value.inLayer`).

- A choice does if one of its sides does.
- A list $x_0, \dots, x_{L-1}$ does if each $x_i^{(i)}$ admits $v_i$ (`Admits`).
- A layer $x$ that is repeated a variable number of times does if $L$ is a multiple of the step within the bounds and $x^{(i)}$ admits each $v_i$. The name of this variable isn't read. -/
def AdmitsLayers (σ : String → Value) : (spec : Value) → List Value → Prop
  | .choice first second, own =>
    AdmitsLayers σ first own ∨ AdmitsLayers σ second own
  | .list items, own => ItemsAdmit σ (items.mapIdx Value.inLayer) own
  | .times _ low high step layer, own =>
    Admits σ (.upTo low high step) (.int own.length) ∧
      ∀ x ∈ numbered own, Admits σ (layer.inLayer x.index) x.item
  | _, _ => False

/-! **The written form of a network.** The _written form_ of a network is the model block (`Dsl.Model`) with the name of the scheme, the field `layers` and then the fields of the ends, and with no requirements or variants. The field `layers` lists the _written layers_, each the list of the written forms of its residual blocks (`Scheme`). -/
def Network.written {S : Scheme} (N : Network S) : Model where
  scheme := S.numerics
  fields := ("layers", .list (N.layers.map (.list <| ·.map S.written))) ::
    S.endFields N.ends

/-! **Instances of a model block.** A network of depth $L$ (`Network`) is an _instance_ of a model block (`Dsl.Model`) if both name the same scheme, each field name of the model block occurs in the network's written form (`Network.written`), and the following holds at some $\sigma$.

- The field `layers` admits the written layers (`AdmitsLayers`).
- Each field of the ends is admitted (`Admits`) by the model block's field of this name, taken in layer $L$ (`Dsl.Value.inLayer`).
- Each field of the model that a residual block of layer $i$ writes is admitted by the model block's field of this name, taken in layer $i$.

A field that the model block lacks counts as the word `none`. -/
def Network.Instantiates {S : Scheme} (N : Network S) (model : Model) : Prop :=
  (model.scheme = S.numerics ∧
    model.fields.map Named.name ⊆ N.written.fields.map Named.name) ∧ ∃ σ,
    AdmitsLayers σ model.layers (N.layers.map (.list <| ·.map S.written)) ∧
    (∀ x ∈ S.endFields N.ends,
      Admits σ ((model.field x.name).inLayer N.layers.length) x.value) ∧
    ∀ layer ∈ numbered N.layers, ∀ b ∈ layer.item, ∀ x ∈ S.modelFields b,
      Admits σ ((model.field x.name).inLayer layer.index) x.value

/-! **Other names.** -/
abbrev Scheme.name := @Scheme.numerics
abbrev Scheme.width := @Scheme.d_model
abbrev Scheme.block := @Scheme.apply
abbrev Run.width := @Run.d_model
abbrev Network.text := @Network.written
abbrev IsAll := @IsConstant

end KL.Eval
