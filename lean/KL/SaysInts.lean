-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysInts.lean: the format integers on layers of attention and neurons. Sizes and switches are the program's. -/
import KL.SaysKit
import KL.Ten
import KL.Wide
namespace KL.Says.Ints
open Finset StatementLanguage Spec KL.Ints
open Ten (Coding halfSteps)

/-! ## Numbers -/
structure Scale where
  (eps target gain floor : ℤ)
  (shift top less lower spill : ℕ)
  coding : Coding
  unsigned : Bool := false
/-- The norms whose source is a map. -/
inductive Mapped | query (head : ℕ) | key (head : ℕ) | output | tiles
/-- Lines go by head and entry, scales by head and pair. A fine v reads the row itself. -/
structure Heads where
  (q k v : ℕ → ℕ → List ℕ → ℤ)
  (firstKey firstValue qScale kScale : ℕ → ℕ → ℤ)
  (qShift kShift shift : ℕ)
  fine : Bool
  value : Ten.Value
  (boost near : ℤ)
  curve : ℤ → ℤ
  scale : ℕ → ℤ
  out : ℕ → ℕ → ℕ → ℤ
  again : ℕ → ℕ → ℕ → ℤ := 0
  (mix far : ℕ → ℕ → ℤ := 0)
  (qSquares kSquares : Mapped → ℕ → ℕ → ℤ := 0)
/-- Lines go by expert and neuron. A group of 128 neurons has a curve and a factor. -/
structure Half where
  (gate up : ℕ → ℕ → List ℕ → ℤ)
  down : ℕ → ℕ → ℕ → ℤ
  curve : ℕ → ℤ → ℤ
  times : ℕ → ℤ
  (shift reach : ℕ)
/-- Narrow experts read their input itself. -/
structure Route where
  lines : ℕ → ℕ → ℤ
  curve : ℤ → ℤ
  cut : ℕ
  narrow : Bool
structure Layer where
  norm : (block : ℕ) → Scale
  heads : Heads
  half : (part : ℕ) → Half
  route : Route
  keep : ℤ
  gain : (block : ℕ) → ℤ
  aside : ℤ := 0
  (target eps : Mapped → ℤ := 0)
  words : KL.Ints.Layer := 0
/-- Tables of angles go by number, set, position and pair. A fine head reads the row in halves of a step. Clamps are told from a position on, if at all. -/
structure Numbers extends Ends where
  layer : ℕ → Layer
  (cos sin : ℕ → ℕ → ℕ → ℕ → ℤ)
  last : Scale
  fine : Bool
  clamps : Option ℕ := none

/-! ## Norms and lines -/
structure Stream where
  (V behind : ℕ → ℤ)
  squares : ℤ
structure Input extends Stream, Row where
  coding : Coding
  less : ℕ
  halved : Bool := false
/-- The clamp of y took off 2 ^ (top - 1) steps or more. From below it must be more, if the excess has a sign. -/
def halved (y : ℤ) (low top : ℕ) (unsigned := false) : Bool := let E := (y - clamp y low top) / 2 ^ low; 2 ^ (top - 1) ≤ |E| ∧ (unsigned ∨ E ≠ -2 ^ (top - 1))
def normed (rule : Option NormRule) (width : ℕ) (N : Scale) (s : Stream) : Input :=
  let root := Int.sqrt (∑ c ∈ range width, s.V c * s.V c + N.eps) + 1; let length := if rule.any (·.floor) then max root N.floor else root
  let b := N.coding.bits + 3 - N.less; let carry := round (N.gain * length) 32; let held := min carry (2 ^ (24 - N.lower) - 1)
  let y c := N.target / length * s.V c / 2 ^ N.shift + 2 ^ (b - 1) + 2 ^ (2 - N.less)
  { s, N with code c := 2 ^ N.less * clamp (y c) (b - N.top) N.top, carry := held, capped := ∑ k ∈ range N.spill, bit (carry - held) k, halved := ∃ c < width, halved (y c) (b - N.top) N.top N.unsigned }
def Input.x (X : Input) (c : ℕ) : ℤ := halfSteps (X.coding.bits + 3) X.less (X.code c)
def columns (K : Coding) (width : ℕ) : ℕ := width / K.parts.length
def feature (K : Coding) (width : ℕ) (n : ℕ → ℤ) (j c : ℕ) : ℤ := ∑ i ∈ range K.parts.length, Code.feature (K.parts.getD i []) (n (columns K width * i + c)) j
/-- With a bias the last 32 entries read as a constant. -/
def biased (bias : Bias) (width : ℕ) (one : ℤ) (n : ℕ → ℤ) (c : ℕ) : ℤ := if bias = .none ∨ c < width - 32 then n c else one
def line (K : Coding) (width : ℕ) (bias : Bias) (n : ℕ → ℤ) (w : List ℕ → ℤ) : ℤ := ∑ j ∈ range K.features, ∑ c ∈ range (columns K width), feature K width (biased bias width 1536 n) j c * w [j, c]
def dot (width : ℕ) (n : ℕ → ℤ) (w : List ℕ → ℤ) : ℤ := ∑ c ∈ range width, n c * w [c]
def Input.line (X : Input) (width : ℕ) (bias : Bias) := Ints.line X.coding width bias (X.code · / 8)
def Layer.factor (L : Layer) (n : Mapped) (squares : ℤ) : ℤ := L.target n / (Int.sqrt (squares + L.eps n) + 1)
structure Branch where
  sum : ℕ → ℤ
  again : ℕ → ℤ := 0
  squares : Mapped → ℤ := 0

/-! ## Attention -/
/-- An entry's pair, its partner, and whether it is the second. -/
def paired : Position → ℕ → ℕ × ℕ × Bool
  | .rotary _ _ _ period .halves _, e => (e % (period / 2), (e + period / 2) % period, period / 2 ≤ e)
  | .none, e => (e, e, false)
  | _, e => (e / 2, if e % 2 = 0 then e + 1 else e - 1, e % 2 = 1)
/-- The table and the set that a head reads. -/
def tableOf : Position → (layer head : ℕ) → ℕ × ℕ
  | .table perLayer sets _, layer, head => (if perLayer then layer else 0, head % sets)
  | _, _, _ => (0, 0)
section
variable (A : Attention) (width : ℕ) (N : Numbers) (l : ℕ) (X : ℕ → Input) (t : ℕ)
local notation "H" => Layer.heads (Numbers.layer N l)
def querySum (n e : ℕ) : ℤ := (X t).line width A.queryBias ((H).q n e)
def keySum (n e : ℕ) : ℤ := if A.firstIsWeight ∧ t = 0 then (H).firstKey n e else (X t).line width A.keyBias ((H).k n e)
def valueSum (n e : ℕ) : ℤ := if A.firstIsWeight ∧ t = 0 then (H).firstValue n e else if (H).fine then dot width (X t).x ((H).v n e) else (X t).line width A.valueBias ((H).v n e)
def squares (m : Mapped) : ℤ := ∑ n ∈ range A.heads, ∑ e ∈ range A.size, (H).qSquares m n e * querySum A width N l X t n e * querySum A width N l X t n e +
  ∑ n ∈ range A.keyHeads, ∑ e ∈ range A.size, (H).kSquares m n e * keySum A width N l X t n e * keySum A width N l X t n e
def headNorm (rule : Option HeadNorm) (m : Mapped) (y : ℤ) : ℤ := if rule.isSome then (N.layer l).factor m (squares A width N l X t m) * y else y
def turned (n : ℕ) (y : ℕ → ℤ) (e : ℕ) : ℤ := let p := paired A.position e; let T := tableOf A.position l n
  if A.position = .none then y e else N.cos T.1 T.2 t p.1 * y e + N.sin T.1 T.2 t p.1 * if p.2.2 then y p.2.1 else -y p.2.1
def query (n e : ℕ) : ℤ := round ((H).qScale n (paired A.position e).1 * turned A N l t n (fun e => headNorm A width N l X t A.queryNorm (.query n) (querySum A width N l X t n e)) e) (H).qShift
def key (n e : ℕ) : ℤ := round ((H).kScale n (paired A.position e).1 * turned A N l t n (fun e => headNorm A width N l X t A.keyNorm (.key n) (keySum A width N l X t n e)) e) (H).kShift
def group (n : ℕ) : ℕ := (A.grouping.group A.heads A.keyHeads n).getD 0
def product (n r : ℕ) : ℤ := ∑ e ∈ range A.size, query A width N l X t n e * key A width N l X r (group A n) e
def score (n r : ℕ) : ℤ := (if A.mixedScores then ∑ z ∈ range 2, (H).mix n z * product A width N l X t (n / 2 * 2 + z) r else (H).boost * product A width N l X t n r) -
  if A.mask.span = .byDistance then (H).far (t / 32 - r / 32) (32 + t % 32 - r % 32) else 0
def mixed (n e : ℕ) : ℤ := let P r := (H).curve (largest (score A width N l X t n) t - score A width N l X t n r); let total := ∑ r ∈ range (t + 1), P r
  round ((2 * (H).scale n + (H).near * total) / (2 * total) * ∑ r ∈ range (t + 1), P r * (H).value.of (valueSum A width N l X r (group A n) e)) (H).shift
def valuesHalved : Bool := let v := (H).value; ∃ n < A.keyHeads, ∃ e < A.size, halved (round (valueSum A width N l X t n e) v.shift + 2 ^ (v.bits - 1)) (v.bits - v.top) v.top
def attention : Branch := let map (w : ℕ → ℕ → ℕ → ℤ) c := ∑ n ∈ range A.heads, ∑ e ∈ range A.size, mixed A width N l X t n e * w c n e
  ⟨map (H).out, map (H).again, squares A width N l X t⟩
end

/-! ## Neurons -/
def Half.neuron (M : Half) (g : ℕ) (gate up : ℤ) : ℤ := round (M.curve g gate * up) M.shift
def Half.adds (M : Half) (rule : Neurons) (sum : (List ℕ → ℤ) → ℤ) (e c : ℕ) : ℤ := ∑ n ∈ range rule.count, M.times (n / 128) * M.neuron (n / 128) (sum (M.gate e n)) (sum (M.up e n)) * M.down e c n
def Route.logit (R : Route) (width : ℕ) (X : Input) (e : ℕ) : ℤ := ∑ c ∈ range width, X.x c * R.lines e c
/-- A line's sum on the input times the best expert's weight. -/
def Route.sum (R : Route) (width : ℕ) (bias : Bias) (X : Input) (best : ℤ) : (List ℕ → ℤ) → ℤ := let n c := round (R.curve best * X.x c) R.cut
  if R.narrow then dot width n else line X.coding width bias (n · + 2 ^ (X.coding.bits - 1))
def experts (rule : Experts) (width : ℕ) (R : Route) (M : Half) (X : Input) : ℕ → ℤ := let best := first (R.logit width X) (rule.router.experts - 1)
  M.adds rule.expert (R.sum width rule.expert.inputBias X (R.logit width X best)) best
section
variable (P : PooledTiles) (w : KL.Ints.Layer) (logit : ℕ → ℤ)
def gap (e : ℕ) : ℤ := P.experts * (largest logit (P.experts - 1) - logit e) + e - first logit (P.experts - 1)
def lifted (e : ℕ) : ℤ := P.experts * (largest logit (P.experts - 1) - word w "words/lift") - gap P logit e
def sigmoidOf (e : ℕ) : ℤ := let k := P.experts.log2; (sigmoid.finer k).value (share.finer k) (lifted P w logit e)
def powerOf (e : ℕ) : ℤ := let k := P.experts.log2 + 10; (exp.finer k).value (coarse.finer k) (gap P logit e) * (exp.finer k).value (fine.finer k) (gap P logit e)
def keyOf (e : ℕ) : ℤ := (word w "words/by_sigmoid" * sigmoidOf P w logit e + w "words/bonus" [e]) * 2 ^ 51 - gap P logit e
def ranked (r : ℕ) : ℕ := first (fun e => if #{x ∈ range P.experts | keyOf P w logit e < keyOf P w logit x} = r then 1 else 0) (P.experts - 1)
def level (r : ℕ) : ℤ := lifted P w logit (ranked P w logit r) / 2 ^ 24
def near (l r : ℕ) : ℤ := if 49 * level P w logit l ≤ 50 * level P w logit r ∨ 50 * level P w logit l ≤ 49 * level P w logit r then 1 else 0
def mark (r : ℕ) : ℤ := w "words/rule" [0, r] + w "words/rule" [1, r] * sigmoidOf P w logit (ranked P w logit r) + w "words/rule" [2, r] * powerOf P logit (ranked P w logit r)
def total (r : ℕ) : ℤ := w "words/rule" [3, r] + w "words/rule" [4, r] * ∑ e ∈ range P.experts, powerOf P logit e + w "words/rule" [5, r] * ∑ k ∈ range P.ranks, mark P w logit k +
  w "words/rule" [6, r] * if r < 2 then ∑ k ∈ range (P.ranks - r), near P w logit r (r + k) * powerOf P logit (ranked P w logit (r + k)) else 0
def tileShare (b : ℕ) : ℤ := ∑ r ∈ range P.ranks, w "words/serves" [0, b, r] * (2 ^ 32 * mark P w logit r / total P w logit r)
def address (b : ℕ) : ℕ := (P.pool - 1 - ∑ r ∈ range P.ranks, w "words/addresses" [b, r, ranked P w logit r]).toNat
end
/-- Half 0 has the tiles' own lines, half 1 the pool, and half 2 the map whose squares the norm reads. -/
def pooled (P : PooledTiles) (width : ℕ) (L : Layer) (X : Input) (c : ℕ) : ℤ :=
  let own := L.half 0; let pool := L.half 1; let logit e := L.route.logit width X e + (L.words "words/bias" [e] - 2 ^ 41); let spot := address P L.words logit
  let both (f : Half → ℕ → ℕ → List ℕ → ℤ) b n := X.line width P.tile.inputBias (f own b n) + L.route.sum width P.tile.inputBias X (largest logit (P.experts - 1)) (f pool (spot b) n)
  let g b n := P.tile.count / 128 * b + n / 128; let h b n := own.neuron (g b n) (both (·.gate) b n) (both (·.up) b n)
  let all (f : ℕ → ℕ → ℤ) := ∑ b ∈ range P.tiles, ∑ n ∈ range P.tile.count, f b n; let second c := all fun b n => h b n * (L.half 2).down b c n
  L.factor .tiles (X.squares + ∑ c ∈ range width, second c * second c) * (all fun b n => own.times (g b n) * h b n * own.down b c n) +
    all fun b n => tileShare P L.words logit b * (own.times (g b n) * h b n) * pool.down (spot b) c n

/-! ## The format -/
def norm (floor := false) (source := NormSource.own) : NormRule := { epsilon := .weight, gain := .scalar, floor, source }
def mapped : HeadNorm := { rule := norm false .map, byHead := true }
def plain (n : Neurons) : Bool := n = { count := n.count, curve := n.curve, inputBias := n.inputBias } ∧ n.curve ∈ [.silu, .table, .ofFormat]
def whole (size : ℕ) : Position → Bool
  | .rotary _ s t p _ g => s = 0 ∧ t = size ∧ p = size ∧ g = .none | .table _ _ c => c = .position | .none => true | .linearBias => false
def takes : Operation → Bool
  | .attention A => A = { A with valueSize := none, grouping := .even, query := none, keys := .direct, keysOfLayer := none, outputBias := .none, valueNorm := none, clamp := none
                                 queryFactor := none, scale := some .scalar, cap := none, selection := .none, sink := false, gate := none, outputNorm := none } ∧
      (∀ x ∈ [A.queryNorm, A.keyNorm], x.all (· = mapped)) ∧ A.mask ∈ [{}, { span := .byDistance }] ∧ A.scoreCurve ∈ [.exponential, .ofFormat] ∧ whole A.size A.position
  | .dense n => plain n
  | .experts E => E = { router := { experts := E.router.experts, top := 1, curve := E.router.curve, divisor := .one }, expert := E.expert, weightOnInput := true } ∧ plain E.expert ∧ E.router.curve ∈ [.sigmoid, .ofFormat]
  | .pooledTiles P => plain P.tile ∧ P.norm = norm false .map ∧ P.experts = 2 ^ P.experts.log2
  | _ => false
def opens (n : Option NormRule) : Bool := n = norm ∨ n = norm true
def supports (a : Architecture) : Bool := a = { a with embeddingGain := .one, learnedPositions := false, embeddingNorm := none, tied := false, logitGain := .one, logitCap := none } ∧ opens a.finalNorm ∧
  ∀ layer ∈ a.layers, layer.length = 2 ∧ ∀ b ∈ layer, b = { b with streamGain := .scalar, branchGain := .one, resultGain := .one } ∧ opens b.before ∧ b.after.all (· = norm false .map) ∧
    ∀ p ∈ b.parts, p = { operation := p.operation } ∧ takes p.operation
/-- A layer's first block has the stream as its code times the carry. The clamps that are told are those of norms and of v; the last block tells of the last norm. -/
def rules : Rules where
  Numbers := Numbers
  Stream := Stream
  Input := Input
  Branch := Branch
  supports := supports
  embed _ N token := ⟨N.embedding token, 0, 0⟩
  enter a N site b := normed b.before a.width ((N.layer site.layer).norm site.block)
  part a N site k o X t := let L := N.layer site.layer; match o with
    | .attention A => attention A a.width N site.layer X t
    | .dense n => { sum := (L.half k).adds n ((X t).line a.width n.inputBias) 0 }
    | .experts E => { sum := experts E a.width L.route (L.half k) (X t) }
    | .pooledTiles P => { sum := pooled P a.width L (X t) }
    | _ => { sum := 0 }
  leave a N site b X y := let L := N.layer site.layer; let again c := (y.map (·.again c)).sum; let squares m := (y.map (·.squares m)).sum
    let factor := if b.after.isSome then L.factor .output (squares .output + ∑ c ∈ range a.width, again c * again c) else L.gain site.block
    ⟨fun c => (if site.block = 0 then X.carry * X.x c else L.keep * X.V c) + X.behind c + factor * (y.map (·.sum c)).sum, fun c => if b.mapAgain then L.aside * again c else 0, squares .tiles⟩
  raises _ _ site X _ := site.block = 0 ∧ X.capped ≠ 0
  halves a N site b t X left := N.clamps.any (· ≤ t) && (X.halved || (b.parts.any fun p => match p.operation with | .attention A => valuesHalved A a.width N site.layer (fun _ => X) t | _ => false) ||
    site = ⟨a.layers.length - 1, 1⟩ && (normed a.finalNorm a.width N.last left).halved)
  finish a N := normed a.finalNorm a.width N.last
  logit a N X := let K := X.coding; let n := columns K a.width
    if N.fine then N.logit a a.width (biased a.headBias a.width 1024 fun c => (X.x c + 3) / 8) else N.logit a (K.features * n) fun k => feature K a.width (biased a.headBias a.width 1536 (X.code · / 8)) (k / n) (k % n)
  probed X c := X.x c
  marked N v := N.unused v = 0
end KL.Says.Ints
