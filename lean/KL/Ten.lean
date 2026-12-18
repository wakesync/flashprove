-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Ten.lean: a transformer of Llama 4's form in integers, at any sizes that Dims takes, under public settings (functions/ints/FUNCTION.md, "The model"). -/
import KL.Soft
namespace KL.Ten
open Finset Spec Ints

/-- The sizes of a model. Each of so many key heads has its queries, and lines are the rows of embedding and head. Replies have only the used tokens. -/
class Dims where
  (width queries heads experts tokens lines used : ℕ)
  fit : (256 ≤ width ∧ width ≤ 8192 ∧ width % 64 = 0) ∧ (0 < queries ∧ 0 < heads ∧ queries * heads ≤ 256) ∧ (0 < experts ∧ experts ≤ 1024) ∧ (0 < used ∧ used ≤ tokens) ∧ tokens ≤ lines ∧ lines ≤ 2 ^ 18 ∧ lines % 256 = 0 ∧ 2 ≤ tokens
namespace Dims
/-- The sizes, or the one that isn't taken. -/
def make (width queries heads experts tokens lines used : ℕ) : Except String Dims :=
  if a : 256 ≤ width ∧ width ≤ 8192 ∧ width % 64 = 0 then if b : 0 < queries ∧ 0 < heads ∧ queries * heads ≤ 256 then if c : 0 < experts ∧ experts ≤ 1024 then if d : 0 < used ∧ used ≤ tokens then
    if e : tokens ≤ lines ∧ lines ≤ 2 ^ 18 ∧ lines % 256 = 0 ∧ 2 ≤ tokens then .ok ⟨width, queries, heads, experts, tokens, lines, used, a, b, c, d, e⟩
    else .error "a vocabulary of 2 to 262144 tokens, on a multiple of 256 lines" else .error "used tokens in the vocabulary" else .error "1 to 1024 experts"
    else .error "1 to 256 heads, as many for each key head" else .error "a width from 256 to 8192 in steps of 64"
variable [D : Dims]
def list : List ℕ := [width, queries, heads, experts, tokens, lines, used]
theorem sizes : (256 ≤ width ∧ width ≤ 8192 ∧ width % 64 = 0) ∧ (0 < queries ∧ queries ≤ 256) ∧ (0 < heads ∧ heads ≤ 256) ∧ queries * heads ≤ 256 ∧ 0 < experts ∧ experts ≤ 1024 :=
  have ⟨a, b, c, _⟩ := D.fit; ⟨a, ⟨b.1, (Nat.le_mul_of_pos_right _ b.2.1).trans b.2.2⟩, ⟨b.2.1, (Nat.le_mul_of_pos_left _ b.1).trans b.2.2⟩, b.2.2, c⟩
/-- Over the root of the width, and over half of that. -/
def root : ℤ := (width.sqrt + 1 : ℕ)
def half : ℤ := (width.sqrt / 2 + 1 : ℕ)
theorem roots : (width : ℤ) ≤ root ^ 2 ∧ 17 ≤ root ∧ root ≤ 91 ∧ root ≤ 2 * half ∧ 2 * half ≤ root + 1 := by
  have a := Nat.lt_succ_sqrt' width; have b : 16 ≤ width.sqrt := Nat.le_sqrt.2 sizes.1.1; have c : width.sqrt < 91 := Nat.sqrt_lt.2 (by have := sizes.1; omega)
  exact ⟨by unfold root; exact_mod_cast a.le, by unfold root half; omega⟩
/-- No sum of bytes on features passes it. -/
def most : ℤ := 3 * 2 ^ 14 * width
theorem most_le : 2 ^ 22 ≤ most ∧ most ≤ 2 ^ 29 := by have := sizes.1; unfold most; omega
end Dims

/-! ## Settings. They hold the widths of tables too, which the function doesn't read. -/
/-- split is no setting: it gives a narrow expert's input as two digits of seven bits. -/
inductive Coding | two | three | fine | finest | split
deriving Inhabited
/-- What each input adds to the features. -/
def Coding.parts : Coding → List Code
  | two => [[(-97, [0, 0, 1, 2, 3, 6, 12, 24, 49, 97]), (124, [-1, -2, 0, 0, -4, -8, -16, -32, -60, -124])]]
  | three => [[(-96, [1, 0, 0, 0, 0, 2, 4, 8, 16]), (112, [1, -1, -2, -4, -8, -13, -26, -52, -104]), (64, [2, 0, 0, 0, 0, 4, 8, 16, 32])],
      [(0, [1, 0, 2, 2, 6, 10, 20, 40, 80]), (0, [1, -1, 1, -1, 1, -1, -2, -4, -8]), (0, [1, -2, 0, -4, -4, -12, -24, -48, -96])]]
  | fine => [codeFine]
  | finest => [codeFinest]
  | split => [[(0, [1, 2, 4, 8, 16, 32, 64, 0, 0, 0, 0, 0, 0, 0]), (-64, [0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 8, 16, 32, 64])]]
def Coding.bits : Coding → ℕ | two => 10 | three => 9 | split => 14 | _ => 11
def Coding.features : Coding → ℕ | two | fine | split => 2 | _ => 3
def Coding.columns [Dims] : Coding → ℕ | three => Dims.width / 2 | _ => Dims.width
/-- Its code may lack some of the three bits under an input (less), and its carry some of 24 (lower). An unsigned excess has the sign of the code's top bit. -/
structure Norm where
  (eps target gain : ℤ)
  (shift top excess root m spill : ℕ)
  (less lower : ℕ := 0)
  unsigned : Bool := false
deriving Inhabited
structure Heads where
  scale : Array ℤ
  shift : ℕ
  reach : Array ℤ
deriving Inhabited
/-- A finer v reads x, and its sums have so many more low bits, which shift includes. -/
structure Value where
  (shift bits top excess finer : ℕ)
deriving Inhabited
/-- lag, slope and lift have a number for the sign and one for each plane of the stages. A long line has what negative gates add to their slope, and a number for each bit under the cut, from the top. spread is for gate and up. -/
structure Group where
  (gate cut : ℕ)
  (half base : ℤ)
  (lag slope lift : List ℤ)
  (long spread : List ℤ := [])
deriving Inhabited
structure Steps where
  left : ℕ
  stages : List (ℕ × ℕ)
  shift : ℕ
deriving Inhabited
/-- bits are those of its last matrix. own bounds its sums, gates those of gate, and column the length of that matrix's columns, unless they are 0. -/
structure Half extends Steps where
  groups : Array Group
  (weight loud : ℤ)
  (bits own : ℕ)
  (gates column : ℕ := 0)
deriving Inhabited
/-- less is the inner norm's. -/
structure Router where
  sigmoid : Curve
  share : Form
  (bits weightBits : ℕ)
  half : Half
  (far under gap : ℕ)
  less : ℕ := 0
/-- before is the less of the norm before it, and column is o's. -/
structure Block where
  rotary : Bool
  (q k : Heads)
  boost : ℤ
  v : Value
  soft : Soft
  scale : Array ℤ
  (weight keep : ℤ)
  bits : ℕ
  (inner outer : Norm)
  code : Coding
  plain : Half
  router : Option Router
  (before column : ℕ := 0)
deriving Inhabited
/-- How a layer joins its segments of keys: their weights by the steps under the top, the first being 2^live. The divisor is finer after the first segment. -/
structure Join where
  (live finer : ℕ)
  weights : List ℤ
deriving Inhabited
/-- For requests of several segments (KL/Every), which have so many keys: the warmth has so many bits under 1. -/
structure Longer where
  (chunk keys bits offset : ℕ)
  warmth : Array ℤ
  joins : Array Join
/-- sum and logit bound the sums on features. The table of cosines and sines goes by position and pair. dims has the sizes. -/
structure Settings where
  code : Coding
  (sum logit unit embedding : ℕ)
  start : Norm
  (cos sin : Array ℤ)
  layers : Array Block
  dims : Dims
  longer : Option Longer := none
attribute [class] Settings
/-- The settings in sight give the sizes. -/
@[reducible] instance Settings.sized [S : Settings] : Dims := S.dims

/-! ## Features and norms -/
/-- Feature j of column c. n is the input plus half its range. -/
def Coding.feature [Dims] (K : Coding) (n : ℕ → ℤ) (j c : ℕ) : ℤ := ∑ i ∈ range K.parts.length, Code.feature (K.parts.getD i []) (n (K.columns * i + c)) j
def line [Dims] (K : Coding) (n : ℕ → ℤ) (w : List ℕ → ℤ) : ℤ := ∑ j ∈ range K.features, ∑ c ∈ range K.columns, K.feature n j c * w [j, c]
def dot [Dims] (n : ℕ → ℤ) (w : List ℕ → ℤ) : ℤ := ∑ c ∈ range Dims.width, n c * w [c]
def Norm.length [Dims] (N : Norm) (V : ℕ → ℤ) : ℤ := Int.sqrt (∑ c ∈ range Dims.width, V c * V c + N.eps) + 1
/-- In eighths of an input's step. -/
def Norm.code [Dims] (N : Norm) (b : ℕ) (V : ℕ → ℤ) (c : ℕ) : ℤ := 2 ^ N.less * clamp (N.target / N.length V * V c / 2 ^ N.shift + 2 ^ (b - N.less - 1) + 2 ^ (2 - N.less)) (b - N.less - N.top) N.top
def sixteenths (b : ℕ) (code : ℤ) : ℤ := 2 * code - 2 ^ b - 7
/-- The same in halves of the step of a code that lacks bits. -/
def halfSteps (b less : ℕ) (code : ℤ) : ℤ := (sixteenths b code - 1) / 2 ^ less + 1
def Norm.row [Dims] (N : Norm) (b : ℕ) (V : ℕ → ℤ) : Row :=
  let carry := round (N.gain * N.length V) 32
  ⟨N.code b V, min carry (2 ^ (24 - N.lower) - 1), ∑ k ∈ range 64, bit (carry - min carry (2 ^ (24 - N.lower) - 1)) k⟩

/-! ## Attention -/
def Value.code (v : Value) (x : ℤ) : ℤ := clamp (round x v.shift + 2 ^ (v.bits - 1)) (v.bits - v.top) v.top
def Value.of (v : Value) (x : ℤ) : ℤ := v.code x - 2 ^ (v.bits - 1)
section
variable (S : Settings) (L : Block) (w : Layer) (X : ℕ → Row)
def sums (key : String) (t : ℕ) (l : List ℕ) : ℤ := line S.code (fun c => (X t).code c / 8) fun k => w key (l ++ k)
def opened (key : String) (t : ℕ) (l : List ℕ) : ℤ := if t = 0 then w ("first_" ++ key) l else sums S w X key t l
/-- Coordinate c of the half p of a head. -/
def rotated (t : ℕ) (y : ℕ → ℤ) (p c : ℕ) : ℤ := if L.rotary then S.cos.getD (64 * t + c) 0 * y p + S.sin.getD (64 * t + c) 0 * if p = 0 then -y 1 else y 0 else y p
def query (t g h p c : ℕ) : ℤ := round (L.q.scale.getD (64 * (Dims.heads * g + h) + c) 0 * rotated S L t (fun p => sums S w X "q" t [g, h, p, c]) p c) L.q.shift
def key (t h p c : ℕ) : ℤ := round (L.k.scale.getD (64 * h + c) 0 * rotated S L t (fun p => opened S w X "k" t [h, p, c]) p c) L.k.shift
def valueSum (t : ℕ) (l : List ℕ) : ℤ := if L.v.finer = 0 then opened S w X "v" t l else if t = 0 then 2 ^ L.v.finer * w "first_v" l else
  dot (fun c => halfSteps (S.code.bits + 3) L.before ((X t).code c)) fun k => w "v" (l ++ k)
def value (t h p c : ℕ) : ℤ := L.v.of (valueSum S L w X t [h, p, c])
def score (t g h r : ℕ) : ℤ := L.boost * ∑ p ∈ range 2, ∑ c ∈ range 64, query S L w X t g h p c * key S L w X r h p c
def middle (t c : ℕ) : ℤ := (X t).carry * halfSteps (S.code.bits + 3) L.before ((X t).code c) + L.weight * ∑ g ∈ range Dims.queries, ∑ h ∈ range Dims.heads, ∑ p ∈ range 2, ∑ k ∈ range 64,
  L.soft.attend (L.scale.getD (Dims.heads * g + h) 0) (score S L w X t g h) (value S L w X · h p k) t * w "o" [c, g, h, p, k]
end

/-! ## Neurons -/
def Group.under (G : Group) (x : ℤ) : ℤ := ∑ k ∈ range G.cut, G.long.getD (G.cut - k) 0 * bit x k
/-- a b + v. -/
def Group.curve (G : Group) (stages : List (ℕ × ℕ)) (x : ℤ) : ℤ :=
  let sign := if x < 0 then -1 else 1; let size := if x < 0 then -1 - x else x
  let whole := size / 2 ^ G.cut; let form (c : List ℤ) := c.headD 0 + weigh (stepBit stages size) 0 c.tail
  sign * (whole - form G.lag) * (sign * form G.slope - if x < 0 then G.long.headD 0 else 0) + (sign * (G.half * whole + form G.lift) + G.base) + G.under x
def Half.group (H : Half) (g : ℕ) : Group := H.groups.getD g default
def Half.neuron (H : Half) (g : ℕ) (gate up : ℤ) : ℤ := round ((H.group g).curve H.stages ((H.group g).gate * gate) * up) H.shift
def Half.count (H : Half) (g : ℕ) : ℤ := if g + 1 = H.groups.size then H.weight * H.loud else H.weight
/-- What a half adds, given a line's sum on its input. Its matrices are read under an index: none, or the expert. -/
def Half.adds (H : Half) (sum : (List ℕ → ℤ) → ℤ) (w : Layer) (name : String) (under : List ℕ) (c : ℕ) : ℤ :=
  ∑ g ∈ range H.groups.size, ∑ j ∈ range 128, H.count g *
    H.neuron g (sum fun k => w (name ++ "gate") (under ++ g :: j :: k)) (sum fun k => w (name ++ "up") (under ++ g :: j :: k)) * w (name ++ "down") (under ++ [c, g, j])
def logit [Dims] (w : Layer) (x : ℕ → ℤ) (e : ℕ) : ℤ := ∑ c ∈ range Dims.width, x c * w "router" [e, c]
/-- Experts whose sums pass three signed bytes are plain bytes, on an input of about 13 bits. -/
def Half.narrow (H : Half) : Bool := 8355711 < H.own
def Router.code (R : Router) (K : Coding) : Coding := if R.half.narrow then .split else K
def Router.cut (R : Router) (K : Coding) : ℕ := R.bits + if R.half.narrow then K.bits - 9 else 4 - R.less
def Router.input [Dims] (R : Router) (K : Coding) (w : Layer) (x : ℕ → ℤ) (c : ℕ) : ℤ := round (R.sigmoid.value R.share (largest (logit w x) (Dims.experts - 1)) * x c) (R.cut K) + 2 ^ ((R.code K).bits - 1)
def Router.sum [Dims] (R : Router) (K : Coding) (n : ℕ → ℤ) : (List ℕ → ℤ) → ℤ := if R.half.narrow then dot (n · - 2 ^ 13) else line K n
def ending [Dims] (L : Block) (w : Layer) (V : ℕ → ℤ) (c : ℕ) : ℤ :=
  let code := L.inner.code (L.code.bits + 3) V; let x c := halfSteps (L.code.bits + 3) L.inner.less (code c)
  L.keep * V c + L.plain.adds (line L.code (code · / 8)) w "" [] c + L.router.elim 0 fun R => R.half.adds (R.sum L.code (R.input L.code w x)) w "routed_" [first (logit w x) (Dims.experts - 1)] c

def Settings.bound (S : Settings) (H : Half) : ℕ := if H.own = 0 then S.sum else H.own
def Half.limit (H : Half) (sum : ℕ) (key : String) : ℕ := if key = "gate" ∧ H.gates ≠ 0 then min H.gates (2 ^ 28) else sum
/-- Layer 0 is the start. -/
def Settings.block (S : Settings) (i : ℕ) : Block := S.layers.getD (i - 1) default
def Settings.outer (S : Settings) (i : ℕ) : Norm := if i = 0 then S.start else (S.block i).outer
def stream (S : Settings) (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Row
  | 0, t => (S.outer 0).row (S.code.bits + 3) (u t)
  | i + 1, t => (S.outer (i + 1)).row (S.code.bits + 3) (ending (S.block (i + 1)) (w (i + 1)) (middle S (S.block (i + 1)) (w (i + 1)) (stream S w u i) t))
end KL.Ten
