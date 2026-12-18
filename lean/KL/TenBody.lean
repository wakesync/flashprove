-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenBody.lean: the one-time rules under public settings (functions/ints/ranges.py), the check of settings, and the body. -/
import KL.TenRules
namespace KL.Ten
open Finset Spec Ints Nemotron
open Llama (pA cA member)

def Coding.gauge : Coding → List (List ℤ)
  | two => [[97, -124], [64, 256]] | three => [[16, -104, 32], [80, -8, -96], [128, 192, 256]] | fine => gaugeFine | finest => gaugeFinest | split => [[1, 0], [0, 1]]
/-- What the features' small multiples across add to a column's square. -/
def Coding.off : Coding → ℤ | two => 100 | three => 49 | fine => 225 | finest => 9770 | split => 2 ^ 41
/-- Lines under this cap have sums within the bound. -/
def Coding.cap [Dims] (K : Coding) (N : Norm) (bound : ℤ) : ℤ := (bound * 2 ^ (K.bits - 1)) ^ 2 / ((N.target / 2 ^ (N.shift + (3 - N.less)) + (Dims.half + 1)) ^ 2 + K.columns * K.off)
/-- The length of x, or of a share of it less so many bits, and the cap on lines that read it. -/
def Norm.plain [Dims] (N : Norm) (cut : ℕ) : ℤ := (2 * N.target / 2 ^ N.shift + 2 * Dims.root) / 2 ^ cut + (Dims.half + 1)
def Norm.cap [Dims] (N : Norm) (bound : ℤ) (cut : ℕ) : ℤ := bound ^ 2 / N.plain cut ^ 2
/-- A matrix that reads no features, whose lines are short. -/
structure Short where
  key : String
  lines : List Var
  cap : ℤ
def Short.limbs (q : Short) : ℕ := (max q.cap.toNat.size 1 + 6) / 7
def Short.rules [Dims] (i : ℕ) (q : Short) : Rules := let w := weight i q.key (each (q.lines ++ [channel])); room ⟨.cell, i, q.key ++ "/limbs0"⟩ q.lines q.limbs (.num q.cap - .sum channel (w * w))
def Short.ok [Dims] (q : Short) (rs : List Range) : Bool := (q.lines.Nodup ∧ ∀ v ∈ q.lines, v.name ≠ 26 ∧ v.name ≠ 6) ∧ (0 ≤ q.cap ∧ q.cap < 128 ^ q.limbs ∧ q.limbs ≤ 17) ∧
  ∃ r ∈ rs, r.key = q.key ∧ tops r.axes = tops q.lines ++ [channel.top] ∧ -1024 ≤ r.least ∧ r.most ≤ 1024
def ranged (key : String) (axes : List Var) (bits : ℕ) : Range := ⟨key, axes, -2 ^ (bits - 1), 2 ^ (bits - 1) - 1, if bits ≤ 16 then 0 else (bits + 6) / 7⟩

namespace Heads
variable (Q : Heads) (i : ℕ) (key : String) (hs : List Var)
def bits : ℕ := (Q.reach.foldl max 0).toNat.size
def limbs : ℕ := (Q.bits + 8) / 7
def data : Data := [(⟨.data, i, key ++ "/scale"⟩, tops (hs ++ [pA, cA]), fun l => Q.scale.getD (64 * KL.flat (tops hs) l + l.getLastD 0) 0),
  (⟨.data, i, key ++ "/reach"⟩, tops hs, fun l => Q.reach.getD (KL.flat (tops hs) l) 0 ^ 2 - 128 * 2 ^ (Q.bits + 4))]
def root (p c p' c' : Var) : Ex := .upTo Q.limbs (fun k => .num (128 ^ k) * held i (key ++ "/root") (.num k :: each (hs ++ [p, c, p', c']))) - pow2 Q.bits
/-- reach^2 less the head's matrix and a root's square. -/
def rest [Dims] (K : Coding) (often : ℤ) : Ex :=
  let y p c := held i (key ++ "/ints_gauge") (each (hs ++ [p, c, gaugeAxis K.features, K.column])); let s p c := given i (key ++ "/scale") (each (hs ++ [p, c]))
  let f p c := weight i ("first_" ++ key) (each (hs ++ [p, c]))
  given i (key ++ "/reach") (each hs) * datum "head/eye" [pA, cA, pB, cB] -
    s pA cA * s pB cB * (.num often * (y pA cA * y pB cB).sums [gaugeAxis K.features, K.column] + if key = "k" then f pA cA * f pB cB else 0) -
    (Q.root i key hs pA cA pI cI * Q.root i key hs pB cB pI cI).sums [pI, cI]
def rooms [Dims] (K : Coding) (often : ℤ) : List Room := let on := hs ++ [pA, cA, pB, cB]; let x := Q.rest i key hs K often
  [atMost (key ++ "/under") on (0 - pow2 (Q.bits + 4)) x (Q.bits + 5), atMost (key ++ "/over") on x (pow2 (Q.bits + 4) - 1) (Q.bits + 5)]
def rules [Dims] (K : Coding) (often : ℤ) : Rules := if Q.reach.size = 0 then {} else
  .all ({within := [(⟨.cell, i, key ++ "/root"⟩, each (Axis.limb Q.limbs :: (hs ++ [pA, cA, pB, cB])), 0, 127)]} :: (Q.rooms i key hs K often).map (·.rules i))
end Heads

variable (S : Settings) (i : ℕ)
/-- A layer's halves, with their names and the axes that their matrices lie under. -/
def Block.halves [Dims] (L : Block) : List (Half × String × List Var) := (L.plain, "", []) :: L.router.toList.map (·.half, "routed_", [expert])
def Half.ranges [Dims] (H : Half) (K : Coding) (name : String) (under : List Var) : List Range :=
  ranged (name ++ "down") (under ++ [channel, H.axis, member]) H.bits :: ["gate", "up"].map fun key => ranged (name ++ key) (under ++ if H.narrow then [H.axis, member, channel] else [H.axis, member, K.axis, K.column]) 8
def ranges : List Range := let L := S.block i; let K := S.code
  [ranged "q" [gA, hA, pA, cA, K.axis, K.column] 8, ranged "k" [hA, pA, cA, K.axis, K.column] 8,
    if L.v.finer = 0 then ranged "v" [hA, pA, cA, K.axis, K.column] 8 else ranged "v" [hA, pA, cA, channel] 11,
    ranged "first_k" [hA, pA, cA] 23, ranged "first_v" [hA, pA, cA] 23, ranged "o" [channel, gA, hA, pA, cA] L.bits] ++
  L.router.toList.map (fun R => ranged "router" [expert, channel] R.weightBits) ++ L.halves.flatMap fun q => q.1.ranges L.code q.2.1 q.2.2
def Settings.cap : ℤ := S.code.cap (S.outer (i - 1)) S.sum
def Half.caps [Dims] (H : Half) (K : Coding) (cap : String → ℤ) (name : String) (under : List Var) : List Cap := if H.narrow then [] else ["gate", "up"].map fun key => ⟨name ++ key, under ++ [H.axis, member], K.gauge, K.column, cap key⟩
def caps : List Cap := let L := S.block i
  ((("q", [gA, hA, pA, cA]) :: ("k", [hA, pA, cA]) :: if L.v.finer = 0 then [("v", [hA, pA, cA])] else []).map fun q => ⟨q.1, q.2, S.code.gauge, S.code.column, S.cap i⟩) ++
  L.halves.flatMap fun q => q.1.caps L.code (L.code.cap L.inner <| q.1.limit (S.bound q.1) ·) q.2.1 q.2.2
def shorts : List Short := let L := S.block i
  (if L.v.finer = 0 then [] else [⟨"v", [hA, pA, cA], (S.outer (i - 1)).cap (S.sum * 2 ^ L.v.finer) 0⟩]) ++ L.halves.flatMap fun q => if q.1.narrow then
    ["gate", "up"].map fun key => ⟨q.2.1 ++ key, q.2.2 ++ [q.1.axis, member], L.inner.cap (q.1.limit (S.bound q.1) key) (L.code.bits - 9)⟩ else []
/-- A matrix whose columns are short. Its rows are the channels, under some axes. -/
structure Column where
  key : String
  (under lines : List Var)
  most : ℕ
def Column.room [Dims] (q : Column) : Room := let w := weight i q.key (each (q.under ++ channel :: q.lines)); ⟨q.key ++ "/limbs0", q.under ++ q.lines, ((q.most ^ 2).size + 6) / 7, .num (q.most ^ 2) - .sum channel (w * w)⟩
def columns : List Column := let L := S.block i
  (⟨"o", [], [gA, hA, pA, cA], L.column⟩ :: L.halves.map fun q => ⟨q.2.1 ++ "down", q.2.2, [q.1.axis, member], q.1.column⟩).filter (·.most ≠ 0)
@[simps] def fellow : Var := ⟨127, 67⟩
/-- Groups of lines under a cap, whose products with one another are small. -/
structure Spread where
  key : String
  under : List Var
  half : Half
  code : Coding
  cap : ℤ
  side : ℕ
namespace Spread
variable (q : Spread)
def most (g : ℕ) : ℤ := (q.half.group g).spread.getD q.side 0 * q.cap / 16
def limbs : ℕ := (max (((List.range q.half.groups.size).map q.most).foldl max 0 ^ 2).toNat.size 1 + 6) / 7
def gram : Ex := held i (q.key ++ "/ints_gram") (each (q.under ++ [q.half.axis, member, fellow]))
def rules [Dims] : Rules := let a := gaugeAxis q.code.features; let y j := held i (q.key ++ "/ints_gauge") (each (q.under ++ [q.half.axis, j, a, q.code.column]))
  .all [{zero := [q.gram i - (y member * y fellow).sums [a, q.code.column]]}, room ⟨.cell, i, q.key ++ "/limbs1"⟩ (q.under ++ [q.half.axis]) q.limbs
    (given i (q.key ++ "/spread") (each [q.half.axis]) - (given i (q.key ++ "/off") (each [member, fellow]) * q.gram i * q.gram i).sums [member, fellow])]
def data : Data := [(⟨.data, i, q.key ++ "/spread"⟩, [q.half.axis.top], fun l => q.most (l.headD 0) ^ 2), (⟨.data, i, q.key ++ "/off"⟩, [127, 127], fun l => if l.getD 0 0 = l.getD 1 0 then 0 else 1)]
end Spread
def Half.spreads (H : Half) : Bool := ¬H.narrow ∧ (H.group 0).spread ≠ []
def spreads : List Spread := let L := S.block i
  (L.halves.filter (·.1.spreads)).flatMap fun q => [("gate", 0), ("up", 1)].map fun k => ⟨q.2.1 ++ k.1, q.2.2, q.1, L.code, L.code.cap L.inner (q.1.limit (S.bound q.1) k.1), k.2⟩
def narrower : Rules := .all ((columns S i).map (·.room i |>.rules i) ++ (spreads S i).map (·.rules i))
def Settings.often : ℤ := -(-S.sum ^ 2 / S.cap i)
def onceAt : Rules := .all ((ranges S i).map (·.rules i) ++ (caps S i).map (·.rules i) ++
  (S.block i).q.rules i "q" [gA, hA] S.code (S.often i) :: (S.block i).k.rules i "k" [hA] S.code (S.often i) :: (shorts S i).map (·.rules i))
@[simps] def word [Dims] : Var := ⟨Dims.lines - 1, 44⟩
def Settings.headCap : ℤ := S.code.cap (S.outer S.layers.size) S.logit
/-- The head's lines are short too. Their inputs have one index. -/
def head : Rules :=
  let K := S.code; let a := gaugeAxis K.features; let y := held 0 "head/lines/ints_gauge" (each [word, a, K.column])
  .all [{zero := [y - .sum K.axis ((Ex.upTo K.features fun n => is a n * .upTo K.features fun j => is K.axis j * .num ((K.gauge.getD n []).getD j 0)) * weight 0 "head/lines" [.on [word], .on [K.axis, K.column]])]
         within := [(⟨.weight, 0, "head/lines"⟩, [.on [word], .on [K.axis, K.column]], -128, 127)]},
    room ⟨.cell, 0, "head/lines/limbs0"⟩ [word] 6 (.num S.headCap - (y * y).sums [a, K.column])]
/-- By row of the gauge that lies across, the most of a line's mean square along it. A second row is less five times the first. -/
def Coding.bars : Coding → List ℕ | two => [121] | three => [225] | fine => [121] | finest => [12, 20] | split => []
def codeOf (G : List (List ℤ)) : Coding := ([Coding.two, .three, .fine, .finest].find? (·.gauge = G)).getD .split
def strayRooms [Dims] (key : String) (lines : List Var) (K : Coding) (times : ℕ) : List Room := K.bars.mapIdx fun r bar =>
  let most := 4096 * K.columns * (bar * times); let row a := held i (key ++ "/ints_gauge") (each lines ++ [.num (K.parts.length + a), .on [K.column]]); let y := if r = 0 then row 0 else row r - 5 * row 0
  ⟨key ++ (if r = 0 then "/stray0" else "/stray1"), lines, (most.size + 6) / 7, .num most - .sum K.column (y * y)⟩
/-- **Lines read little of the strays.** The head's may read four times as much. -/
def coded : List (String × List Var × Coding × ℕ) := if i = 0 then [("head/lines", [word], S.code, 4)] else (caps S i).map fun q => (q.key, q.lines, codeOf q.gauge, 1)
def strays : List Room := (coded S i).flatMap fun x => strayRooms i x.1 x.2.1 x.2.2.1 x.2.2.2
/-- The one-time rules but for those on strays. -/
def bounding : List Rules := head S :: (List.range S.layers.size).map fun i => .all [onceAt S (i + 1), narrower S (i + 1)]
def once : Rules := let more i := Rules.all ((strays S i).map (·.rules i)); .all (head S :: more 0 :: (List.range S.layers.size).map fun j => let i := j + 1
  .all [.all ((ranges S i).map (·.rules i) ++ (caps S i).map (·.rules i)), more i, .all ((S.block i).q.rules i "q" [gA, hA] S.code (S.often i) :: (S.block i).k.rules i "k" [hA] S.code (S.often i) :: (shorts S i).map (·.rules i)), narrower S i])
def onceData : Data := boundData.tail ++ (List.range S.layers.size).flatMap fun i => (S.block (i + 1)).q.data (i + 1) "q" [gA, hA] ++ (S.block (i + 1)).k.data (i + 1) "k" [hA] ++ (spreads S (i + 1)).flatMap (·.data (i + 1))

/-! ## Settings under which no rule wraps -/
def within (a : Array ℤ) (most : ℤ) : Bool := a.all (|·| ≤ most)
/-- The most that a form, the curve and the half's output come to, on any planes. -/
def Half.span (H : Half) (sum g f : ℕ) : ℤ := ∑ k ∈ range (H.planes + 1), |H.coef sum g f k|
def Half.peak (H : Half) (sum g : ℕ) : ℤ := H.span sum g 0 * H.span sum g 1 + H.span sum g 2
def Half.most (H : Half) (sum : ℕ) : ℤ := ∑ g ∈ range H.groups.size, 128 * (|H.count g| * (H.peak sum g * sum / 2 ^ H.shift + 2) * 2 ^ (H.bits - 1))
def Group.ok (G : Group) (H : Half) : Bool := G.gate ∣ 96 ∧ G.cut ≤ (H.stages.headD (0, 0)).2 ∧ ∀ c ∈ [G.lag, G.slope, G.lift], H.left + c.length = H.planes
def Half.ok (H : Half) (sum : ℕ) : Bool := H.toSteps.ok ∧ 0 < H.groups.size ∧ H.bits ≤ 16 ∧ ∀ g < H.groups.size, (H.group g).ok H ∧ H.limit sum "gate" * (H.group g).gate < H.steps.sum + 2 ^ H.left ∧ ∀ f < 3, H.span sum g f ≤ 2 ^ 40
def Router.ok (R : Router) : Bool := R.sigmoid.low ≤ 48 ∧ |R.sigmoid.offset| ≤ 2 ^ 50 ∧ R.far ≤ 20 ∧ R.under ≤ 20 ∧ R.gap ≤ 100 ∧ R.bits ≤ 16 ∧ R.weightBits ≤ 16 ∧
  ∀ q ∈ [(0, 0), (1, 0), (0, 1)], R.sigmoid.scan R.sigmoid.lowest q.1 q.2 [(R.share, 0, 2 ^ R.bits)]
def Heads.ok [Dims] (Q : Heads) : Bool := within Q.scale (2 ^ 20) ∧ 8 ≤ Q.shift ∧ Q.shift ≤ 31 ∧ Dims.most ≤ 2 ^ (20 + Q.shift)
def Block.middle [Dims] (L : Block) : ℤ := 2 ^ 39 + |L.weight| * (Dims.queries * Dims.heads * 128 * 2 ^ 15 * 2 ^ (L.bits - 1))
def Block.bounded (L : Block) : Bool := (L.v.finer ≤ 8 ∧ ¬L.plain.narrow ∧ ∀ R ∈ L.router, 0 < R.bits ∧ R.less = L.inner.less ∧ (R.half.narrow → L.inner.less = 0)) ∧ ∀ q ∈ L.halves, S.bound q.1 ≤ 2 ^ 28 ∧ (¬q.1.narrow → ∀ key ∈ ["gate", "up"], L.code.cap L.inner (q.1.limit (S.bound q.1) key) < 128 ^ 6)
def Block.ok (L : Block) : Bool := (L.q.ok ∧ L.k.ok ∧ |L.boost| ≤ 2 ^ 10 ∧ L.v.ok ∧ L.soft.ok ∧ within L.scale (2 ^ 60) ∧ L.bits ≤ 16) ∧
  (L.inner.ok (L.code.bits + 3) ∧ L.outer.ok (S.code.bits + 3) ∧ L.bounded S ∧ ∀ R ∈ L.router, R.ok) ∧ (∀ q ∈ L.halves, q.1.ok (S.bound q.1)) ∧
  L.middle ≤ 2 ^ 57 ∧ |L.keep| * L.middle + L.plain.most (S.bound L.plain) + L.router.elim 0 (fun R => R.half.most (S.bound R.half)) ≤ 2 ^ 57
def Settings.ok : Bool := S.sum ≤ 2 ^ 28 ∧ S.embedding ≤ 27 ∧ within S.cos (2 ^ 13) ∧ within S.sin (2 ^ 13) ∧ S.start.ok (S.code.bits + 3) ∧ S.layers.all (·.ok S) ∧
  ∀ i < S.layers.size, (∀ q ∈ shorts S (i + 1), q.ok (ranges S (i + 1))) ∧ (S.block (i + 1)).before = (S.outer i).less

/-- The positions that the table of angles holds. -/
def Settings.rows : ℕ := S.cos.size / 64
/-- The bits of a margin between logits. -/
def Settings.width : ℕ := (2 * S.logit + 32 * 2 ^ S.unit).size
def body : Body where
  channel := channel
  inputs := ⟨S.code.features * S.code.columns - 1, 21⟩
  probes := S.layers.size + 1
  most := 2 ^ (S.embedding - 1)
  Format := (once S).Passes (onceData S)
  out w u t k := S.code.feature (fun c => (stream S w u S.layers.size t).code c / 8) (k / S.code.columns) (k % S.code.columns)
  probed w u i t c := halfSteps (S.code.bits + 3) (S.outer i).less ((stream S w u i t).code c)
  capped w u i t := if i = 0 then 0 else (stream S w u (i - 1) t).capped
  outName := ⟨.cell, S.layers.size, "stream/features"⟩
  probedName i := ⟨.cell, i, "stream/x"⟩
  cappedEx B i := if i = 0 then 0 else (S.outer (i - 1)).capped B (i - 1)
  data B := (⟨.data, 0, "number"⟩, tops [expert], fun l => l.getD 0 0) :: (@tileData B.reach _ B ++ (List.range (S.layers.size + 1)).flatMap (data S B))
  tabs B := (List.range (S.layers.size + 1)).flatMap (@tables S B · B.reach)
  rules B := .all ((List.range (S.layers.size + 1)).map (@layer S B · B.reach))
  onceData := onceData S
  once := once S
/-- Untrusted. -/
def naming [Reach] (B : Batch) : Naming := { Llama.naming B with axes := [(Coding.two.axis, "two"), (Coding.three.column, "d?"), (Coding.three.part, "part"), (word, "h_group h_block h_piece h_entry v_lane"),
  ((body S).inputs, "two part d?"), ((body S).inputs, "three part d?"), ((body S).inputs, "three d?"), (fellow, "column_dense2 column_dense3"), (fellow, "column_neurons2 column_neurons3"), (word, "v_part v_block v_piece v_entry v_lane"),
  (channel, "part d?"), (gA, "query"), (hA, "head*"), (expert, "share expert*"), (expert, "owner expert*")] ++ ((S.layers.toList.flatMap fun L => L.halves.map (·.1.axis)).dedup.flatMap fun v =>
    [(v, "dense0 dense1"), (v, "neurons0 neurons1"), (v, s!"groups{v.top + 1}_0 groups{v.top + 1}_1")]) ++ (List.map (fun n => (Axis.limb n, s!"limb{n}")) [1, 2, 11, 15, 17] ++ (Llama.naming B).axes) }
end KL.Ten
