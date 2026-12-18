-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarRules.lean: the far function's rules between its two ends (functions/far/tokens.py, rules.py, total.py). -/
import KL.Bf16Rules
import KL.FarF
import KL.FarSeats
import KL.SpecLate
namespace KL.Far
open Spec Nemotron Dy Bf16
open Lin (plane pick weighed)
open Nemotron.Axis (keyspan)

/-- The rows of a band, which program, and the first program's labels and the offset of class 1. -/
structure Setting where
  g : ℕ
  total : Bool := false
  (first : ℕ := 130560) (second : ℕ := 16896) (offset : ℕ := 49152)
deriving DecidableEq
/-- Labels plus lift lie in 1 .. count. The tables of class 0 and 1 have so many labels; phi goes to an earlier push. -/
structure Push where
  (lift count labels others : ℕ)
  phi : ℕ → ℤ := 0
/-- The middle of rung l's table, and the most that the rung below reads. -/
def centre (l : ℕ) : ℕ := if l = 64 then 8448 else 2144
def utmost (l : ℕ) : ℕ := if l = 1 then 2885 else if l = 2 then 245 else if l = 3 then 80 else 69
namespace Setting
variable (P : Setting)
def mid : ℕ := if P.total then 8448 else P.second / 256 * 128
def apart : ℕ := if P.total then 2304 else P.offset
def pushes : ℕ := if P.total then 66 else 2
def push : ℕ → Push
  | 0 => if P.total then ⟨2304, 51968, 47616, 49664, 0⟩ else ⟨2 ^ 18, 2 ^ 19 + P.offset, P.first, P.first, 0⟩
  | 1 => let n := if P.total then 16896 else P.second; let lift := max (8193 - P.mid) 1; ⟨lift, max 16385 (n + lift), n, n, fun x => (x + 127) / 128⟩
  | l + 1 => let n := if l = 1 then 7168 else if l = 64 then 16896 else 4608; ⟨1, n + 1, n, n, fun x => 16 * (utmost l - max (-70) (min (x - centre l : ℤ) (utmost l)))⟩
/-- The pushes that serve push j. -/
def serving (j : ℕ) : List ℕ := if j = 0 then if P.total then [1, 2] else [1] else if 2 ≤ j ∧ j < 65 then [j + 1] else []
def ok (Z : Frame) (B : Seats) : Prop := Z.ok B.toBatch ∧ B.ok ∧ Z.turns = B.rows ∧ Z.sources ≤ 256 ∧ 0 < P.g ∧ P.g ∣ B.rows ∧ 0 < P.first ∧ P.first ≤ 2 ^ 18 ∧ 0 < P.second ∧ P.second ≤ 2 ^ 17 ∧ P.offset ≤ 2 ^ 18 ∧ Z.bound
end Setting

/-! ## Codes -/
/-- The one-hots begin at high, low, power and rank, and have so many planes. -/
structure Code where
  (width highs low power powers rank ranks : ℕ)
  rules : List Never
  (mantissa raised : Lin)
  hashed : List Lin
def signRules (low both : ℕ) (sign : Lin) : List Never := (spelled low 15).mapIdx fun k x => bitRule (x + sign - (2 : ℤ) * plane (both + k))
def signed (k : ℕ) : ℤ := (-1) ^ (k / 8) * (128 + k % 8 * 16)
namespace First
def sign : Lin := among 0 15 (8 ≤ ·)
def lacking : Lin := pick 34 6 ([256, -256].getD · 0)
def exponent : Lin := pick 34 6 (fun k => (k - 1 : ℕ)) - state 40 27 + Lin.number 67 8
def scale (floor : ℕ) : Lin := pick 40 27 fun k => 4 ^ (k - floor)
def top : Lin := pick 0 15 fun k => (k % 8 + 9) ^ 2
def code : Code where
  width := 75; highs := 15; low := 15; power := 34; powers := 6; rank := 40; ranks := 27
  rules := [hot 0 15, hot 15 15, hot 34 6, hot 40 27] ++ signRules 15 30 sign ++ [never (among 34 6 (· = 0)) sign, never (among 34 6 (· = 1)) (1 - sign),
    never (among 34 6 (· < 2)) (among 40 27 (0 < ·)), never (among 40 27 (0 < ·)) (Lin.number 67 8)]
  mantissa := pick 0 15 signed + state 15 15 - (2 : ℤ) * Lin.number 30 4
  raised := pick 34 6 fun k => 2 ^ (max k 2 - 1)
  hashed := spelled 15 15 ++ spelled 0 15 ++ spelled 34 6 ++ (spelled 40 27 ++ [0, 0, 0]).zipWith (· + ·) (planes 67 8) ++ [weighed 40 27 1]
end First
namespace Total
def level : Lin := state 47 65 - pick 35 12 fun p => (p / 4 : ℕ)
def code : Code where
  width := 112; highs := 16; low := 16; power := 35; powers := 12; rank := 47; ranks := 65
  rules := [hot 0 16, hot 16 15, hot 35 12, hot 47 65] ++ signRules 16 31 (weighed 8 8 1) ++ [never (among 0 16 (· = 0)) (2 - among 16 15 (· = 0) - among 35 12 (· = 0)),
    never (among 35 12 (· = 0)) (2 - among 0 16 (· = 0) - among 47 65 (· = 0)), never (plane 111) (among 35 12 (1 < · % 4))]
  mantissa := weighed 0 16 signed + state 16 15 - (2 : ℤ) * Lin.number 31 4
  raised := weighed 35 12 (2 ^ ·)
  hashed := spelled 16 15 ++ (List.range 4).map (fun b => weighed 0 16 fun k => if k.testBit b then 1 else 0) ++ spelled 35 12 ++ spelled 47 65
end Total
def Setting.code (P : Setting) : Code := if P.total then Total.code else First.code
def Code.laid (K : Code) (t : Cell) : Rules := { zero := K.rules.map (·.ex t 0), bits := [(t, K.width)] }
def Code.coded (K : Code) (t : Cell) : Tab := let codes : Cell := ⟨{ t.table with key := t.table.key ++ "/codes" }, t.ixs⟩
  ⟨t, K.width, [], K.laid t ++ { zero := K.hashed.mapIdx fun k f => f.ex t 0 - codes.plane k }⟩

/-! ## Axes -/
variable (P : Setting) (Z : Frame) (B : Seats) (i j : ℕ)
@[simps] def band : Var := ⟨B.rows / P.g - 1, 64⟩
@[simps] def inBand : Var := ⟨P.g - 1, 65⟩
@[simps] def keyCard : Var := ⟨B.cards - 1, 66⟩
@[simps] def keySlot : Var := ⟨B.slots - 1, 67⟩
@[simps] def block : Var := ⟨B.rows / P.g - 1, 68⟩
@[simps] def inBlock : Var := ⟨P.g - 1, 69⟩
@[simps] def label : Var := ⟨(P.push j).count - 1, 70⟩
@[simps] def listed (n : ℕ) : Var := ⟨n - 1, 71⟩
@[simps] def octave (n : ℕ) : Var := ⟨n - 1, 72⟩
@[simps] def step : Var := ⟨255, 73⟩
/-- A mantissa's halves, and the link's rank, which the total program cuts in two. Those of keys are named 10 higher. -/
@[simps] def high (key : ℕ) : Var := ⟨7, 74 + key⟩
@[simps] def low (key : ℕ) : Var := ⟨15, 75 + key⟩
@[simps] def up (key : ℕ) : Var := ⟨if P.total then if key = 0 then 67 else 65 else 26, 76 + key⟩
@[simps] def down (key : ℕ) : Var := ⟨3, 77 + key⟩
def linked (key : ℕ) : List Var := up P key :: if P.total then [down key] else []
@[simps] def shifted : Var := ⟨if P.total then 16 else 27, 78⟩
@[simps] def whole : Var := ⟨259, 79⟩
@[simps] def rung : Var := ⟨64, 80⟩
@[simps] def states (n : ℕ) : Var := ⟨n, 88⟩
@[simps] def another : Var := ⟨3, 89⟩
@[simps] def spare : Var := ⟨31, 81⟩
@[simps] def last : Var := ⟨1, 83⟩
@[simps] def anyPlane (width : ℕ) : Var := ⟨width - 1, 90⟩
@[simps] def nth (n : ℕ) : Var := ⟨n - 1, 91⟩
def keyIx : List Ix := [.on [keyCard B], .on [keySlot B], .on [keyspan B.toBatch, Axis.key]]
def keyAxes : List Var := [keyCard B, keySlot B, keyspan B.toBatch, Axis.key]
def pairIx : List Ix := tok B.toBatch [Z.head] ++ keyIx B
def cell (key : String) (ixs : List Ix) : Ex := .leaf ⟨.cell, i, key⟩ ixs
def plain (zero : List Ex) : Both := { plain := { zero } }

/-! ## Tokens -/
def queries : Site := Bf16.queries Z B.toBatch i
def keys : Site := site i turnedEntry "k" "turned" (tok B.toBatch [] ++ channel Z.source)
def values : Site := site i valueEntry "v" "value" (tok B.toBatch [] ++ channel Z.source)
def mixes : Site := site i farEntry "o" "far_mixed" (tok B.toBatch [] ++ channel Z.head)
def queryWords : Words := if P.total then ⟨i, "query", tok B.toBatch [Z.head], 24, [("factor", 0, 2), ("above", 2, 2), ("under", 4, 6), ("over", 10, 6), ("margin", 16, 6)]⟩
  else ⟨i, "query", tok B.toBatch [Z.head], 16, [("factor", 0, 1), ("above", 1, 1), ("under", 2, 6), ("over", 8, 6)]⟩
def turning (turn : String) (point : ℕ) : Dy := ⟨Ex.sums [trig, half] (.leaf ⟨.long, i, turn⟩ (.on [B.span, pos] :: each [pair, trig, half]) * datum "rotation" [trig, side, other]), point⟩
def heating : Dy := Dy.sums [warmth, portion] (Ex.sum last (.leaf ⟨.data, 0, "heated"⟩ [.on [B.card, B.slot, last], .on [warmth]] * datum "is_last" [B.span, pos, last]) * long i "heat/short" (each [warmth, portion]) 16)
def querySum : Dy := sum other (turning B i "turn_q/short" 117 * heating B i * plainSums B.toBatch i "q_sums/distance" Z.head other)
def keySum : Dy := sum other (turning B i "turn_k" 133 * plainSums B.toBatch i "k_sums/distance" Z.source other)
def valuePlate (x : Dy) : Plate := single (values Z B i) (times Z i (first Z B.toBatch i x) "v" (channel Z.source))
def middlePlate (x : Dy) : Plate := single (middles Z B.toBatch i) (x + Dy.sums [Z.head, pair, side] ((mixes Z B i).value * weights i "o" (.on [Z.d] :: channel Z.head)))
/-- A store's rules without its size and value, which only codes read. -/
def unread (s : Site) (S : Dy) : Both := let R := s.rules S; { R with exact := { R.exact with zero := (R.exact.zero.eraseIdx 11).eraseIdx 7 } }

/-! ## Held tables -/
def codes (s : Site) : Cell := ⟨⟨.cell, i, s.table.table.key ++ "_codes"⟩, s.table.ixs⟩
/-- A stored form of the codes, at these further axes. -/
def part (s : Site) (role : String) (more : List Var := []) (ixs := s.table.ixs) : Ex := cell i (s.table.table.key ++ "_codes/" ++ role) (ixs ++ each more)
def rows (ixs := tok B.toBatch [Z.head]) : Cell := ⟨⟨.cell, i, "rows"⟩, ixs⟩
def reaches (ixs := tok B.toBatch [Z.source]) : Cell := ⟨⟨.cell, i, "keys"⟩, ixs⟩
def copies (card : Ix := .on [B.card]) (rest := each [Z.head, Z.source, spare]) : Cell := ⟨⟨.cell, i, "copies"⟩, card :: rest⟩
def picked : Ex := (copies Z B i (.on [B.card]) (each [Z.head, Z.source] ++ [.num 0])).plane 0
def live : Ex := .sum Z.source (picked Z B i)
/-- A tensor's entry at a on the axis v. -/
def readAt (v : Var) (a : Aff) (x : Ex) : Ex := .sum v (.tie (var v) a * x)
def planeAt (t : Cell) (width : ℕ) (a : Aff) : Ex := readAt (anyPlane width) a (.leaf t.table (.on [anyPlane width] :: t.ixs))
/-- Whether a one-hot is in the state on the axis of states. -/
def stateAt (t : Cell) (width first n : ℕ) : Ex := let x := planeAt t width (shift first (nth n)); let a := var (states n)
  .sum (nth n) (.tie a (shift 1 (nth n)) * x) + .tie a (num 0) * (1 - .sum (nth n) x)
/-- The codes' entry rules, and their one-hots by state. -/
def hots (s : Site) (key : ℕ) : Rules := let K := P.code; let t := codes i s; let f (role : String) (vs : List Var) := part i s role vs; let z := K.highs - 15
  let is (role : String) (first n : ℕ) := f role [states n] - stateAt t K.width first n; let at' (z : ℕ) := readAt (states K.highs) (shift z (high key)) (f "high_states" [states K.highs])
  K.laid t ++ { zero := [is "high_states" 0 K.highs, is "low_states" K.low 15, is "rank_states" K.rank K.ranks, f "signed" [high key] - (at' z - at' (z + 8)),
    f "mantissa_states" [high key, low key] - f "signed" [high key] * f "low_states" [low key]] ++
    if P.total then [is "power_states" K.power 12, f "below" [down key] - .sum (states 12) (datum "link/quarter" [states 12, down key] * f "power_states" [states 12])] else [] }
/-- The ties of a store to its codes. -/
def tiesBy (s : Site) (size level : Ex) (least : ℤ) (lift : Ex) : Both := let f (x : Lin) := x.ex (codes i s) 0; let both := part i s "mantissa" * part i s "power"
  plain ([part i s "mantissa" - f P.code.mantissa, part i s "power" - f P.code.raised] ++
    if P.total then [both - 64 * size, f Total.level - level]
    else [both - f First.lacking - size, 4 * level + f First.exponent - 127 + .num least + lift])
def ties (s : Site) : ℤ → Ex → Both := tiesBy P i s (s.form Store.reading.size) (s.form Store.level)
def square (s : Site) : Ex := Ex.sums [pair, side] (part i s "scale" * part i s "top")
def squares (s : Site) (floor : ℕ) : List Ex := [part i s "scale" - (First.scale floor).ex (codes i s) 0, part i s "top" - First.top.ex (codes i s) 0]
def lift : Ex := (reaches Z B i).number 0 8 - 99
/-- The same all through a request. -/
def sameInRequest (first n : ℕ) : Ex := (reaches Z B i).number first n - Ex.sums [keyCard B, keySlot B]
  (.leaf ⟨.data, 0, "to_first"⟩ [.on [B.card, B.slot], .on [keyCard B, keySlot B]] * (reaches Z B i [.on [keyCard B], .on [keySlot B], .num 0, .on [Z.source]]).number first n)
/-- Bits, entry rules and bounding rules of rows, keys and copies. -/
def bounding : Rules := let r := rows Z B i; let k := reaches Z B i; let c := copies Z B i; let all := r.number 0 7 + r.number 7 7 + r.number 14 7 - 126
  { bits := (c, 2) :: if P.total then [(r, 258)] else [(r, 128), (k, 76)]
    zero := live Z B i * (live Z B i - 1) :: if P.total then [] else
      [r.number 0 7 * r.number 7 7, all * all, square i (queries Z B i) - r.number 21 45, square i (keys Z B i) + k.number 42 34 - k.number 8 34,
        .sum Z.source (picked Z B i * k.number 8 34) * r.number 21 45 + r.number 66 62 - r.number 14 7 * r.number 14 7 * .num (2 ^ 48), sameInRequest Z B i 0 8, sameInRequest Z B i 8 34] ++
      squares i (queries Z B i) 12 ++ squares i (keys Z B i) 18 }

def sameCopies : Both := plain ([0, 1].map fun k => (copies Z B i).plane k - (copies Z B i (.num 0)).plane k)

/-! ## Pairs -/
def onPair (key : String) (more : List Ix := []) : Ex := cell i key (pairIx Z B ++ more)
def ofPush (key : String) (more : List Ix := []) : Ex := onPair Z B (128 * i + j) key more
def sameSlot : Ex := .tie (var B.card) (var (keyCard B)) * .tie (var B.slot) (var (keySlot B))
def inSquare : Ex := .tie (radix [B.span, pos]) (radix [band P B, inBand P]) * .tie (radix [keyspan B.toBatch, Axis.key]) (radix [block P B, inBlock P])
def later : Ex := Ex.sums [band P B, inBand P, block P B, inBlock P] (sameSlot B * inSquare P B * .tie (var (band P B)) (var (block P B)) * datum "pairs/upper" [inBand P, inBlock P])
/-- Under a layout, dead rows have no pairs. -/
def living : Ex := datum "living" ([B.card, B.slot, B.span] ++ if 32 ∣ P.g then [] else [pos])
def ifAlive (a : Ex) : Ex := if B.packed then a * living P B else a
def ifLiving (a : Dy) : Dy := if B.packed then a * living P B else a
def gate (c : String := "") : Ex := onPair Z B i ("pairs/gate" ++ c)
def linkTable : Ex := let on := Ix.on (linked P 0 ++ linked P 10); let size (key : ℕ) := Ex.leaf ⟨.data, 0, "link/size"⟩ [.on [high key, low key]]
  .sum (shifted P) (.leaf ⟨.data, 0, "link/shift"⟩ [on, .on [shifted P]] * .leaf ⟨.data, 0, "link/table"⟩ [.on [shifted P], .on [high 0, low 0], .on [high 10, low 10]]) +
    if P.total then .sum whole (.leaf ⟨.data, 0, "link/whole"⟩ [on, .on [whole]] * datum "link/powers" [whole]) * size 0 * size 10 else 0
/-- The entries' weights on the link's ranks, and the keys' on those of queries. -/
def links : List Ex := let q (role : String) (vs : List Var) := part i (queries Z B i) role vs; let k (role : String) (vs : List Var) := part i (keys Z B i) role vs; let n := states P.code.ranks; let R := q "rank_states" [n]
  (k "looked" (linked P 0 ++ [high 0, low 0]) - Ex.sums (linked P 10 ++ [high 10, low 10]) (linkTable P * k "ranks" (linked P 10) * k "mantissa_states" [high 10, low 10])) ::
  if P.total then [q "stepped" [rung, up P 0] - readAt n ((var rung).add (var (up P 0))) R, q "coarse" [rung, up P 0, down 0] - q "stepped" [rung, up P 0] * q "below" [down 0],
    q "fine" [up P 0, down 0] - (.sum n (.tie (shift 1 n) (var (up P 0)) * R) * part i (queries Z B i) "below" [] ((queries Z B i).table.ixs ++ [.num 0]) * .tie (var (down 0)) (num 3) +
      .sum n (.tie (shift 2 n) (var (up P 0)) * R) * readAt another (shift 1 (down 0)) (q "below" [another])),
    k "ranks" [up P 10, down 10] - k "rank_states" [up P 10] * k "below" [down 10]]
  else [q "coarse" [up P 0] - readAt n (shift 8 (up P 0)) R, q "fine" [up P 0] - readAt n (shift 1 (up P 0)) R, k "ranks" [up P 10] - readAt n (shift 1 (up P 10)) (k "rank_states" [n])]
/-- A sum of rounded products. -/
def products (ranks : Ex) : Ex := let A := [high 0, low 0]
  Ex.sums ([Z.source, pair, side] ++ linked P 0 ++ A) (picked Z B i * ranks * part i (queries Z B i) "mantissa_states" A * part i (keys Z B i) "looked" (linked P 0 ++ A) (keyIx B ++ channel Z.source))
def coarse (l : ℕ) : Ex := onPair Z B i "pairs/c" (if P.total then [.num l] else [])
/-- Digit l of 2,048 R in base 16; the last has all that is above. -/
def digit (l : ℕ) : Ex := let r := rows Z B i
  if l < 2 then 0 else if l = 2 then 8 * r.plane 0 else if l < 64 then r.number (4 * l - 11) 4 else r.number 245 13 - 4096
def distance : ℕ → Ex
  | 0 => let r := rows Z B i
    (if P.total then 16 * coarse P Z B i 1 + .num (16 * utmost 1) else 2048 * (r.number 0 7 - r.number 7 7)) - coarse P Z B i 0 + .num (P.mid / 128 : ℕ) + .num P.apart * later P B
  | 1 => onPair Z B i "pairs/s" - 128 * coarse P Z B i 0 + .num P.mid
  | l + 1 => digit Z B i l - coarse P Z B i l + .num (centre l) + if l < 64 then 16 * coarse P Z B i (l + 1) + .num (16 * utmost (l + 1)) else 0
/-- The one-hot at label a. -/
def hotAt (a : Aff) : Ex := readAt (label P j) ((num ((P.push j).lift - 1)).add a) (ofPush Z B i j "pairs/H" [.on [label P j]])
def inTable (n : ℕ) : Ex := .sum (listed n) (hotAt P Z B i j (var (listed n)))
def phi : Ex := let y := listed (P.push j).labels; .sum y (hotAt P Z B i j (var y) * .leaf ⟨.data, j, "pairs/phi"⟩ [.on [y]])
/-- What holds of all that is uncommitted by its definition. -/
def defined : Rules := let G := gate Z B i; let alive := ifAlive P B (live Z B i); let l := if P.total then [rung] else []
  .all ({ zero := links P Z B i ++ [
    G - (sameSlot B * Ex.sums [band P B, block P B] (Ex.sums [inBand P, inBlock P] (inSquare P B) * datum "pairs/below" [band P B, block P B]) * alive +
      datum "pairs/earlier" [B.card, B.slot, keyCard B, keySlot B] * alive * (copies Z B i (.on [B.card]) [.num 0, .num 0, .num 0]).plane 1),
    gate Z B i "1" - G * later P B, gate Z B i "0" - (G - gate Z B i "1"), onPair Z B i "pairs/s" - products P Z B i (part i (queries Z B i) "fine" (linked P 0)),
    onPair Z B i "pairs/c" (each l) - products P Z B i (part i (queries Z B i) "coarse" (l ++ linked P 0))] } ::
  (List.range P.pushes).map fun j => let f (key : String) := ofPush Z B i j key; let x := [Ix.on [label P j]]; let H := ofPush Z B i j "pairs/H" x
    { zero := [f "pairs/d" - distance P Z B i j, f "pairs/gated" - G * f "pairs/d", f "pairs/b" - (f "pairs/gated" + .num ((P.push j).lift - 1 : ℕ) * G - .total ((P.serving j).map (phi P Z B i · * G))),
        H * f "pairs/b" - H * .leaf ⟨.data, j, "pairs/index"⟩ x]
      within := [(⟨.cell, 128 * i + j, "pairs/H"⟩, pairIx Z B ++ x, 0, 1)] })
def Setting.octaves (P : Setting) : ℕ := if P.total then 176 else 168
/-- **What the chain proves**: every label lies in its table. Then the weights by octave. -/
def tabled : Rules := let o := octave P.octaves; .mk ((onPair Z B i "pairs/low" (each [o]) - .sum step (hotAt P Z B i 0 (radix [o, step]) * gate Z B i "0" * datum "pairs/lo" [o, step])) ::
  (List.range P.pushes).map fun j => let x := P.push j; let f := inTable P Z B i j
    gate Z B i - if j = 0 then gate Z B i "0" * f x.labels + gate Z B i "1" * f x.others else gate Z B i * f x.labels) [] []
def total : Dy := long i "pairs/total" (tok B.toBatch [Z.head]) 179
def mix : Dy := long i "pairs/mix" (tok B.toBatch [] ++ channel Z.head) 312
def revived : Dy := long i "pairs/other" (tok B.toBatch [Z.head]) 179
def seenAt (ixs : List Ix) : Dy := long i "pairs/seen" (ixs ++ channel Z.head) 133
/-- The sum of weight x y over a row's pairs, on n octaves from the first. -/
def implicit (hi : String) (first n : ℕ) (y : Dy) : Dy := let o := octave P.octaves
  Dy.sums (keyAxes B ++ [listed n]) (readAt o (shift first (listed n)) (onPair Z B i "pairs/low" (each [o])) * long 0 hi (each [listed n]) 179 * y)
def sums : List Dy := [seenAt Z i (tok B.toBatch []) - sum Z.source (picked Z B i * (values Z B i).value), total Z B i - implicit P Z B i "pairs/hi" 0 168 1,
  mix Z B i - implicit P Z B i "pairs/hi" 0 168 (seenAt Z i (keyIx B))] ++ if P.total then [revived Z B i - implicit P Z B i "pairs/more" 168 8 1] else []
/-- All that the laws on ranges need. -/
def needs : Rules := .all [hots P i (queries Z B i) 0, hots P i (keys Z B i) 10, bounding P Z B i, defined P Z B i]
def ranges : Bound := .mk (needs P Z B i) <| .mk [picked Z B i * live Z B i - picked Z B i] [] <| ["", "0", "1"].map (fun c => ((⟨.cell, i, "pairs/gate" ++ c⟩ : Nm), pairIx Z B, (0 : ℤ), (1 : ℤ))) ++ (List.range P.pushes).map fun j => ((⟨.cell, 128 * i + j, "pairs/b"⟩ : Nm), pairIx Z B, (0 : ℤ), (((P.push j).count - 1 : ℕ) : ℤ))
def common : List Dy :=
  [long i "turn_q/short" (each [Z.turn, pair, trig, half]) 117 - weights i "turn_q" (each [Z.turn, pair, trig, half]), long i "heat/short" (each [warmth, portion]) 16 - weights i "heat" (each [warmth, portion]),
   picks Z i - weights i "heard" (each [Z.head, Z.source]), (copies Z B i).plane 0 - picks Z i, (copies Z B i).plane 1 - weights i "far" [.num 0, .num 0]]
def given (x : Dy) : List Dy :=
  (plainSums B.toBatch i "q_sums/distance" Z.head - times Z i (first Z B.toBatch i x) "q" (channel Z.head)) :: (plainSums B.toBatch i "k_sums/distance" Z.source - times Z i (first Z B.toBatch i x) "k" (channel Z.source)) :: common Z B i
def idle : Dy := 1 - ifLiving P B (sum Z.source (picks Z i))
def means : List Dy := let f := (queryWords P Z B i).field
  [f "factor" - f "above" - two 24, f "factor" * total Z B i * two 179 + f "factor" * idle P Z B i * two 179 + f "under" - two 203, f "factor" * (f "under" + f "over" + 1) + f "under" - two 203] ++
  if P.total then [(256 * (total Z B i + idle P Z B i) + revived Z B i - 1) * two 179 - 1 - f "margin"] else []
/-- Up to the pairs' weights, and from there on. -/
def earlyRules (x : Dy) : List Both := [normRules Z B.toBatch i "norm1" "numbers1" x, exactly (given Z B i x), unread (queries Z B i) (querySum Z B i), unread (keys Z B i) (keySum Z B i), (valuePlate Z B i x).loose,
  { plain := needs P Z B i }, { plain := tabled P Z B i }, ties P i (queries Z B i) 14 (.sum Z.source (picked Z B i * lift Z B i)), ties P i (keys Z B i) 28 (-lift Z B i)]
def lateRules (x : Dy) : List Both := [sameCopies Z B i, (queryWords P Z B i).rules, exactly (sums P Z B i), exactly (means P Z B i),
  (mixes Z B i).rules ((queryWords P Z B i).field "factor" * two (-24) * mix Z B i), (middlePlate Z B i x).loose]

/-! ## All layers -/
/-- The words that a batch reads: all but sources. -/
def shapes : List (String × List Ix) := (Bf16.shapes Z i).filter (·.1 ≠ "sources") ++ farShapes Z
def layerRules : Both := .all (spelledOut i (shapes Z i) :: (earlyRules P Z B i (streamEx Z B.toBatch i) ++ lateRules P Z B i (streamEx Z B.toBatch i)) ++ secondRules Z B.toBatch i)
def bodyRules : Both := .all (spelledOut 0 (lastShapes Z) :: normRules Z B.toBatch 0 "last/norm" "last/numbers" (streamEx Z B.toBatch Z.layers) :: (List.range Z.layers).map (layerRules P Z B))
/-- One for each kind of table; those from the third on, q's first, are the exact function's. -/
def plates : List Plate := let Z : Frame := ⟨0, 0, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩; let B : Seats := ⟨⟨0, 0, 0, false⟩, 0⟩
  [keys Z B 0, values Z B 0].map (fun s => single s.relaid s.given) ++ Bf16.plates.drop 2
def codedTabs : List Tab := let Z : Frame := ⟨0, 0, 0, 0, 0, 0, 0, false, [], [], [], [], [], [], false, false, false⟩; let B : Seats := ⟨⟨0, 0, 0, false⟩, 0⟩
  [(mixes Z B 0).relaid.coded, P.code.coded ⟨⟨.cell, 0, "q_codes/laid"⟩, asLaid⟩, P.code.coded ⟨⟨.cell, 0, "k_codes/laid"⟩, asLaid⟩, (values Z B 0).relaid.coded] ++ Bf16.codedTabs.drop 1
def truth (p : Prop) [Decidable p] : ℤ := if p then 1 else 0
/-- near(a b 2 ^ (k - 16)), for k under 44 -/
def rounded (a b k : ℕ) : ℤ := ((128 + a) * (128 + b) * 2 ^ (k + 1) / 2 ^ 16 + 1) / 2
def linkData : Data := let m := volume (tops (linked P 0)); let n := volume (tops (linked P 10)); let first := if P.total then 261 else 26; let none := (shifted P).top; let both (l : List ℕ) := l.headD 0 / n + l.headD 0 % n
  [(⟨.data, 0, "link/shift"⟩, [m * n - 1, none], fun l => truth (l.getD 1 0 = if first ≤ both l ∧ both l < first + none then both l - first else none)),
   (⟨.data, 0, "link/table"⟩, [none, 127, 127], fun l => if l.headD 0 = none then 0 else rounded (l.getD 1 0) (l.getD 2 0) (l.headD 0))] ++
  if P.total then [(⟨.data, 0, "link/whole"⟩, [m * n - 1, 259], fun l => truth (l.getD 1 0 = both l - 276)), (⟨.data, 0, "link/powers"⟩, [259], fun l => if l.headD 0 = 0 then 0 else (2 ^ (l.headD 0 - 1) : ℤ).bmod prime.toNat),
    (⟨.data, 0, "link/size"⟩, [127], fun l => 128 + l.headD 0), (⟨.data, 0, "link/quarter"⟩, [12, 3], fun l => truth (l.getD 1 0 = l.headD 0 % 4))] else []
def bodyData : Data := let at' (l : List ℕ) (k : ℕ) := l.getD k 0
  Bf16.rotation ++ [(⟨.data, 0, "is_last"⟩, tops [B.span, pos, last], fun l => truth (at' l 2 = (32 * at' l 0 + at' l 1 + 1) / B.rows)),
    (⟨.data, 0, "pairs/upper"⟩, tops [inBand P, inBlock P], fun l => truth (at' l 0 < at' l 1)), (⟨.data, 0, "pairs/below"⟩, tops [band P B, block P B], fun l => truth (at' l 1 ≤ at' l 0)),
    (⟨.data, 0, "pairs/lo"⟩, [P.octaves - 1, 255], fun l => curve.getD (at' l 1) 0)] ++ linkData P ++
  (List.range P.pushes).flatMap fun j => [(⟨.data, j, "pairs/index"⟩, [(label P j).top], fun l => (at' l 0 : ℤ)), (⟨.data, j, "pairs/phi"⟩, [(P.push j).labels - 1], fun l => (P.push j).phi (at' l 0))]
/-- What depends on the layout. -/
def seatData (Y : Plan) : Data := let at' (l : List ℕ) (k : ℕ) := l.getD k 0; let n := B.count - 1
  [(⟨.data, 0, "heated"⟩, [2 * B.count - 1, 255], fun l => let s := at' l 0 / 2; truth (at' l 1 = B.part Y (s / B.slots) (s % B.slots) + at' l 0 % 2)),
    (⟨.data, 0, "to_first"⟩, [n, n], fun l => truth (at' l 1 = B.seat (B.request Y (at' l 0 / B.slots) (at' l 0 % B.slots)))),
    (⟨.data, 0, "pairs/earlier"⟩, tops [B.card, B.slot, keyCard B, keySlot B], fun l => truth (B.request Y (at' l 2) (at' l 3) = B.request Y (at' l 0) (at' l 1) ∧ B.number (at' l 2) (at' l 3) < B.number (at' l 0) (at' l 1)))] ++
  if B.packed then [(⟨.data, 0, "living"⟩, tops ([B.card, B.slot, B.span] ++ if 32 ∣ P.g then [] else [pos]), fun l => truth ((32 * at' l 2 + at' l 3) / P.g * P.g < B.alive Y (B.number (at' l 0) (at' l 1))))] else []
def longData : Data := Bf16.longData Z B.toBatch ++ (queryWords P Z B 0).data ++ [(⟨.long, 0, "pairs/hi"⟩, [167], fun l => 2 ^ (167 - l.headD 0)), (⟨.long, 0, "pairs/more"⟩, [7], fun l => 2 ^ (7 - l.headD 0))]
def bounds : List Bound := (List.range Z.layers).map (ranges P Z B)
/-- **What the body owes for soundness**, under any layout: rows under n of a request read only these. No format is needed. -/
def Forces : Prop := ∀ Y W L (u : ℕ → ℕ → ℚ) e n, B.admits Y → Ok e → Based (bodyData P B ++ seatData P B Y) W → Beside (longData P Z B) W L → (bodyRules P Z B).Hold L →
  let f := B.request Y (e B.card) (e B.slot); B.Holds Y f n → (∀ t < n, ∀ c < Z.width, L ⟨.long, 0, "embedded"⟩ (B.at' f t ++ [c]) / 2 ^ 133 = u t c) →
  let t := B.part Y (e B.card) (e B.slot) * B.rows + row B.toBatch e; t < n → ∀ i ≤ Z.layers, (probedEx Z B.toBatch i).val L e = probed Z B.rows (numbers W.weights) u i t (e Z.d)
/-- **The laws on the labels' ranges.** -/
def Ranged : Prop := ∀ Y, B.admits Y → ∀ q ∈ bounds P Z B, q.Holds (bodyData P B ++ seatData P B Y)
end KL.Far
