-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuBody.lean: the families side by side: streams, identities, the head's input, switches and masks (functions/menu: rules.py, ranges.py). -/
import KL.MenuTurns
import KL.ModelRules
namespace KL.Menu
open Finset Spec Nemotron
open Ints (three atMost)
variable [Depth] (fs : List Family) (w : Tensors) (B : Batch) (i : ℕ)

/-! ## The function -/
def skips : String := "mask/all/identity"
def depth : ℕ := #{i ∈ range layers | w (i + 1) skips [0] = 0}
/-- The value in the model's family. -/
def own (f : Family → ℤ) : ℤ := (fs.map fun F => F.on 0 w "family" * f F).sum
def pick (l : List Form) (j : ℕ) : Form := l.getD j (0, [])
variable (u : ℕ → ℕ → ℤ) in
def formed (f : Family → Form) (t c : ℕ) : ℤ := if c < width w then own fs w fun F => (f F).of (F.code w u (min i (depth w)) t c) else 0
def caps (u : ℕ → ℕ → ℤ) (t : ℕ) : ℤ := own fs w fun F => (if i ≤ depth w then F.now w u i t else 0) + if 0 < i ∧ i - 1 ≤ depth w then F.later w u (i - 1) t else 0

/-! ## A batch's rules -/
@[simps] def unit : Var := ⟨0, 90⟩
@[simps] def line : Var := ⟨tokens - 1, 44⟩
def byFamily (f : Family → Ex) : Ex := .total (fs.map fun F => F.switch 0 "family" * f F)
def formsOn (v : Var) (l : List Form) (t : Cell) : Ex := .upTo 3 fun j => .tie (var v) (num j) * (pick l j).on t
def featuresOn (F : Family) : Ex := let f := formsOn three F.features (stream B i)
  match F.fixed with | none => f | some q => let k := Ex.leaf ⟨.weight, 0, q.1⟩ [.on [channel]]; f - k * f + (.upTo 3 fun j => .tie (var three) (num j) * .num (q.2.getD j 0)) * k
def headInput : Nm := ⟨.cell, layers, "head/input"⟩
def headEx : Ex := .leaf headInput (B.token ++ [.on [byte, channel]])
def lines (key : String) (vs : List Var) : Ex := .leaf ⟨.weight, 0, key⟩ [.on [line], .on vs]
def streamRules : Rules where
  zero := [x B i - wide.on * byFamily fs (·.x.on (stream B i)), features B i - wide.on * byFamily fs (featuresOn B i), x B i - x B i * wide.on] ++
    if i = 0 then [] else [word i skips * wide.on * ((stream B i).number 0 14 - (stream B (i - 1)).number 0 14)]
  bits := [(stream B i, 14)]
def masks : List Mask := wide :: bytes :: (List.range (layers + 1)).flatMap fun i => fs.flatMap (·.masks i)
def switches : List String := if i = 0 then fs.map (·.key "family") else skips :: fs.flatMap fun F => (F.whole :: F.parts.flatMap (·.2)).map F.key
def bitRule (a : Ex) : Ex := a - a * a
def Family.inside (F : Family) : List (String × String) := F.parts.flatMap fun q => q.2.map (·, q.1)
def Family.partOf (F : Family) (i : ℕ) (part whole : String) : Ex := F.switch (i + 1) part - F.switch (i + 1) part * F.switch (i + 1) whole
/-- Both programs have these: masks and switches are bits, a part is on only with its whole, and the lines of the ends are 0 past the live channels. -/
def both : List Ex := (masks fs).map (bitRule ·.on) ++ ((List.range (layers + 1)).flatMap fun i => (switches fs i).map fun k => bitRule (.leaf ⟨.weight, i, k⟩ [.on [unit]])) ++
  (((List.range layers).flatMap fun i => fs.flatMap fun F => F.inside.map fun q => F.partOf i q.1 q.2) ++
  [("embedding/lines", [channel], wide), ("head/lines", [byte, channel], wide), ("head/lines", [byte, channel], bytes)].map fun q => lines q.1 q.2.1 - lines q.1 q.2.1 * q.2.2.on)
def headOn (F : Family) : Ex := F.ownHead.elim (formsOn byte F.head (stream B layers)) fun h => .tie (var byte) (num 0) * h B
/-- Codes are 0 past the live channels, and parts of parts are on only with the whole. -/
def deeper : Rules := { zero := ((List.range (layers + 1)).map fun i => let x := Ex.leaf (stream B i).table (.on [⟨13, 94⟩] :: (stream B i).ixs); x - x * wide.on) ++ (List.range layers).flatMap fun i => fs.flatMap fun F => F.inside.flatMap fun p => (F.inside.filter (·.1 = p.2)).map fun q => F.partOf i p.1 q.2 }
def headRules : List Ex := [headEx B - bytes.on * wide.on * byFamily fs (headOn B), headEx B - headEx B * wide.on, headEx B - headEx B * bytes.on]
def rules : Rules := .all ({ zero := headRules fs B ++ both fs } :: (List.range (layers + 1)).map fun i => .all (streamRules fs B i :: fs.map (·.rules B i)))

/-! ## One-time rules -/
namespace Mask
variable (m : Mask)
def coarse : Var := ⟨(m.axis.top + 1) / m.grain - 1, 91⟩
def fine : Var := ⟨m.grain - 1, 92⟩
def before : Var := ⟨m.coarse.top - 1, 93⟩
def raw (x : Ix) : Ex := .leaf ⟨.weight, m.layer, m.key⟩ [x]
/-- The repeat, and a one only after a one. -/
def rules : List Ex := [.leaf m.name [.on [m.coarse, m.fine]] - m.raw (.on [m.coarse]), .sum m.coarse (.tie (var m.coarse) (shift 1 m.before) * m.raw (.on [m.coarse])) * (m.raw (.on [m.before]) - 1),
  m.raw (.on [m.coarse]) - m.raw (.on [m.coarse]) * m.raw (.num 0)]
def entries : Ex := .num m.grain * .sum m.coarse (m.raw (.on [m.coarse]))
def ok : Bool := 0 < m.grain ∧ m.grain ∣ m.axis.top + 1
end Mask
def layerOnce : List Ex := (word (i + 1) skips + .total (fs.map fun F => F.switch (i + 1) F.whole) - 1) :: (if i + 1 < layers then [word (i + 1) skips * (1 - word (i + 2) skips)] else []) ++
  fs.flatMap fun F => F.switch (i + 1) F.whole * (1 - F.switch 0 "family") :: F.parts.map (fun q => F.switch (i + 1) q.1 - .total (q.2.map (F.switch (i + 1)))) ++
    (F.needs (i + 1)).map fun q => F.switch (i + 1) q.1 * (1 - q.2.raw (.num 0))
def logit : ℕ := 2 ^ 31 - 33 * 2 ^ 21
def rooms : List Room := let n key := word 0 ("model/" ++ key); let l := lines "head/lines" [inputs]
  [atMost "menu/wide" [] wide.entries (n "wide" * n "wide") 17, atMost "menu/half_root" [] (wide.entries + 1) (4 * (n "half_root" + 1) * (n "half_root" + 1)) 17,
    atMost "menu/lines" [line] (.sum inputs (l * l)) (n "head_cap" * (1 - .leaf ⟨.weight, 0, "head/unused"⟩ [.on [line]])) 45,
    atMost "menu/logit" [] (n "gain" * n "gain" * n "head_cap" * byFamily fs (·.squares)) (.num (4096 * logit ^ 2)) 74]
def common : Rules := .all ({
  zero := [byFamily fs (fun _ => 1) - 1, bytes.on - byFamily fs fun F => .upTo F.head.length fun j => .tie (var byte) (num j), 1 - wide.raw (.num 0), word 1 skips] ++ both fs ++ (masks fs).flatMap (·.rules) ++ (List.range layers).flatMap (layerOnce fs)
  within := (⟨.weight, 0, "head/lines"⟩, [.on [line], .on [inputs]], -2 ^ 14, 2 ^ 14 - 1) :: (⟨.weight, 0, "head/unused"⟩, [.on [line]], 0, 1) :: numbers.map fun q => (⟨.weight, 0, "model/" ++ q.1⟩, [.on [unit]], 0, 2 ^ q.2 - 1) } :: ((rooms fs).map (·.rules 0) ++ [@positions Depth.reach _]))
def commonKeys : List String := (rooms fs).map (·.key) ++ @positionKeys Depth.reach _

def known : Known := fun n => if n.kind ≠ .weight ∨ n.layer ≠ 0 then none else if n.key = wide.key then some ([15], 1) else if n.key = wide.name.key then some ([8191], 1) else if n.key = "head/lines" then some (tops [line, inputs], 2 ^ 14)
  else if n.key = "head/unused" then some ([line.top], 1) else if n.key ∈ switches fs 0 then some ([0], 1) else (numbers.find? ("model/" ++ ·.1 = n.key)).map fun q => ([0], 2 ^ q.2)
def Form.ok (f : Form) : Bool := f.2.length ≤ 14 ∧ -2 ^ 15 ≤ f.1 + (f.2.map (min 0)).sum ∧ f.1 + (f.2.map (max 0)).sum ≤ 2 ^ 15
def ok : Bool := (masks fs).all (·.ok) ∧ (rooms fs).all (·.tame (known fs)) ∧ fs.length ≤ 99 ∧ fs.all fun F => ((F.x :: F.features ++ F.head).all (·.ok) ∧ (F.head.length ≤ 3 ∧ (F.ownHead.isSome → F.head.length = 1)) ∧ F.squares.reads [] []) ∧
  F.parts.all (·.2.length ≤ 99) ∧ (∀ i < layers, (F.needs (i + 1)).all (·.2 ∈ masks fs)) ∧ ∀ q ∈ F.fixed, ∀ j < 3, |q.2.getD j 0| ≤ 2 ^ 15

def body : Body where
  channel := channel
  inputs := inputs
  probes := layers + 1
  most := most
  Format w := (common fs).Passes [] w ∧ ∀ F ∈ fs, F.Format w
  out w u t c := if c % 8192 < width w then own fs w fun F => F.input w (F.code w u (depth w) t) (c / 8192) (c % 8192) else 0
  probed w u i := formed fs w i u (·.x)
  capped w u i := caps fs w i u
  outName := headInput
  probedName i := ⟨.cell, i, "stream/x"⟩
  cappedEx B i := .total (fs.map fun F => F.nowEx B i + if i = 0 then 0 else F.laterEx B (i - 1))
  data B := tileData B ++ fs.flatMap (·.data B)
  tabs B := (List.range (layers + 1)).flatMap fun i => fs.flatMap (·.tabs B i)
  rules := rules fs
  onceData := fs.flatMap (·.onceData)
  once := .all (common fs :: fs.map (·.once))
def model : Ends.Model := { Ends.Model.ofPair B (body fs) true true tokens (31 + Nat.clog 2 (8192 * (layers + 1))) 1 (-most, 2 ^ 22 + 127 * 257) (-2 ^ 14, 2 ^ 14 - 1) with vocabulary := tokens, blocks := Depth.blocks, gauged := true, gained := true, bent := Depth.plus, atOnce := Depth.atOnce, eased := Depth.parted, lasts := Depth.reach.long, closes := 8192 }
/-- Untrusted. A family may name its tensors; else a key follows the layer's name. -/
def naming : Naming where
  name n := let at' := if n.layer = 0 then "start/" else s!"layer{n.layer - 1}/"
    fs.reverse.findSome? (·.naming B |>.name n) <|> if n = headInput then some (n.key, 0) else if n.kind = .data ∨ n.kind = .guard ∨ n.layer = 0 ∧ (n = embedded ∨ ["model/", "head/", "embedding/"].any (n.key.startsWith ·)) then none
    else if n.key.startsWith "mask/" then some (if n.layer = 0 ∧ ¬ n.key.endsWith "/family" then n.key else "mask/" ++ at' ++ n.key.drop 5, 0)
    else some (at' ++ if n.key ∈ ["stream/x", "stream/features"] then (n.key.drop 7).toString else n.key, 0)
  axes := [(channel, "d0 d1 d2 d3 d4 d"), (inputs, "head_byte d0 d1 d2 d3 d4 d"), (byte, "head_byte"), (three, "three"), (letI := fold B; letI := Depth.reach; Axis.tile B, "row fold"), (letI := fold B; letI := Depth.reach; Axis.tile B, "tile_row fold"), (Axis.keyspan B, "keyspan"), (Axis.key, "key"), (B.listed, "listed_span*"), (B.own, "listed_span*"),
    (Ints.anyCard, "card")] ++ (letI := Depth.reach; [(anySpan, "all_spans"), (spanBefore, "all_spans_but_one"), (spanBefore, "span_but_one"), (placeBefore, "pos_but_one")]) ++ (masks fs).map (·.coarse, "all") ++ (List.range 18).map (fun n => (Axis.limb n, s!"limb{n}")) ++ fs.flatMap (·.naming B |>.axes)
end KL.Menu
