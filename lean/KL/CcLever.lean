-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CcLever.lean: a frame's words by name, and the rules that hold committed numbers to public ones. Place i is layer i + 1 of the words. -/
import KL.Narrow
import KL.MenuLine
namespace KL.Menu
attribute [-instance] Spec.Reach.short
attribute [local instance] Menu.Depth.reach
open Spec Narrow Nemotron
namespace Views
def shown (i : ℕ) (key : String) : String := if i = 0 then key else s!"mask/layer{i - 1}/" ++ key.drop 5
def switch (F : String) (i : ℕ) (kind : String) : Narrow.Word := ⟨if i = 0 then s!"mask/start/{F}/{kind}" else s!"mask/layer{i - 1}/{F}/{kind}", word i ("mask/" ++ F ++ "/" ++ kind)⟩
def turns (i : ℕ) : Narrow.Word := ⟨s!"layer{i - 1}/ints/turns", word i "ints/turns"⟩
def heats : Narrow.Word := ⟨"model/ints/heats", word 0 "model/ints/heats"⟩
def still (i : ℕ) : Narrow.Word := ⟨s!"layer{i - 1}/wide/still", word i "wide/ints/still"⟩
/-- A row of numbers with its printed name. -/
abbrev Run := String × (ℕ → Ex)
def Run.at (r : Run) (j : ℕ) : Narrow.Word := ⟨s!"{r.1}@{j}", r.2 j⟩
def picked (i : ℕ) : Run := (s!"layer{i - 1}/wide/pick", fun j => .leaf ⟨.weight, i, "wide/words/pick"⟩ [.num j])
/-- What a key at this distance loses. -/
def lost (i : ℕ) : Run := (s!"layer{i - 1}/wide/far", fun d => .leaf ⟨.weight, i, "wide/words/far"⟩ [.num (d / 32), .num (32 + d % 32)])
def lastRun : Run := ("model/wide/last", fun j => .leaf ⟨.weight, 0, "wide/words/last"⟩ [.num j])
variable [Depth]
/-- The number of a mask's live grains, the same from 1, and its bits. -/
def grains (m : Mask) : Narrow.Word := ⟨shown m.layer m.key ++ if Depth.parted ∧ m.key ∈ ["mask/routed0", "mask/s0"] then "_groups" else "", .sum m.coarse (m.raw (.on [m.coarse]))⟩
def fromOne (m : Mask) : Narrow.Word := ⟨(grains m).shown ++ "+", (grains m).ex + 1 - m.raw (.num 0)⟩
def bits (m : Mask) : Run := ((grains m).shown, fun j => m.raw (.num j))
def size (k : ℕ) (ms : List Mask) : Size := ⟨k * (ms.map (·.grain)).prod, ms.map grains⟩
/-- The masks among the words that make a family's mask. -/
def raw (K : Parts) (m : Mask) : List Mask := if Depth.parted then m.inParts K else [m]
/-- How the families lie in parts, computed once. -/
structure Kit where
  (ints super pick broad : Parts)
@[noinline] def kit (D : Llama.Dial) : Kit := ⟨intsParts D, superParts, pickParts, broadParts⟩
/-- Mask j of super. -/
def mask (K L : Parts) (j : ℕ) : List Mask := (raw K (Super.Hybrid.grained ((Super.Hybrid.masks 0).getD j wide))).flatMap (raw L)
/-- Untrusted: the words and rows that lines name. -/
@[noinline] def words (fs : List Family) : List Narrow.Word :=
  (masks fs).flatMap (fun m => [grains m, fromOne m]) ++ (List.range (layers + 1)).flatMap fun i => (if i = 0 then [heats] else [turns i, still i]) ++
    fs.flatMap fun F => (if i = 0 then ["family"] else F.whole :: F.parts.flatMap fun q => q.1 :: q.2).map (switch F.name i)
@[noinline] def runs (fs : List Family) : List Run := lastRun :: (masks fs).map bits ++ (List.range layers).flatMap fun i => [picked (i + 1), lost (i + 1)]
end Views
namespace Levers
variable [Depth]
/-- The weights as a family has them. -/
def seen (K : Parts) (w : Tensors) : Tensors := if Depth.parted then K.seen w else w

/-! ## tokens -/
/-- A public vector of bits, named by the lever's number. -/
def vector (k : ℕ) (name : String) (v : Var) (f : ℕ → Bool) : Nm × List ℕ × (List ℕ → ℤ) := (⟨.data, 0, s!"spec/{k}/{name}"⟩, [v.top], fun l => if f (l.headD 0) then 1 else 0)
def along (q : Nm × List ℕ × (List ℕ → ℤ)) (v : Var) : Ex := .leaf q.1 [.on [v]]
@[simps] def high : Var := ⟨Menu.tokens / 512 - 1, 98⟩
@[simps] def low : Var := ⟨511, 99⟩
def past (k n : ℕ) := vector k "past" high (n / 512 < ·)
def edge (k n : ℕ) := vector k "edge" high (· = n / 512)
def rest (k n : ℕ) := vector k "rest" low (n % 512 ≤ ·)
/-- **Just the tokens from n on are unused.** -/
def tokens : Lever where
  name := "tokens"
  rules k _ s gate := let n := (s.headD 0).toNat; { zero := [gate * (.leaf ⟨.weight, 0, "head/unused"⟩ [.on [high, low]] - along (past k n) high - along (edge k n) high * along (rest k n) low)] }
  data k _ s := let n := (s.headD 0).toNat; [past k n, edge k n, rest k n]
  naming := { axes := [(high, "v_part v_block"), (high, "v_owner v_block"), (low, "v_piece v_entry v_lane")] }
  sample _ s := [(⟨.weight, 0, "head/unused"⟩, fun l => if (s.headD 0).toNat ≤ l.headD 0 then 1 else 0)]
  Means _ s w := ∀ v < Menu.tokens, w 0 "head/unused" [v] = if v < (s.headD 0).toNat then 0 else 1

/-! ## pin -/
/-- Where a field's numbers are committed: tensors along the text's last axis (or two limbs of 48 bits), fixed first indices, and for each axis of the text the frame's axes with their masks. joined: the first two are one index. dealt: the text goes card by card.
The tensors are there under the switch, and hold numbers from least to most. -/
structure Spot where
  (layer : ℕ) (keys : List String) (least most : ℤ) (ahead : List ℕ := []) (axes : List (List (Var × Option Mask)) := []) (joined : Bool := false) (under : List (ℕ × String) := []) (limbs : Bool := false) (dealt : Bool := false)
namespace Spot
variable (S : Spot) (s : List ℤ)
omit [Depth] in
section
def vars : List Var := S.axes.flatten.map (·.1)
def masks : List Mask := S.axes.flatten.filterMap (·.2)
def counted : List Mask := S.masks.eraseDupsBy (·.key = ·.key)
def ixs : List Ix := S.ahead.map .num ++ match S.joined, S.vars with | true, a :: b :: l => .on [a, b] :: Nemotron.each l | _, l => Nemotron.each l
/-- A value has a count for each mask, and then the numbers. With counts of 0, one number stands for all. -/
def bare : Bool := s.headD 0 = 0
def numbers : List ℤ := s.drop (max 1 S.counted.length)
def live (x : Var × Option Mask) : ℕ := x.2.elim (x.1.top + 1) fun m => m.grain * ((((S.counted.map (·.key)).zip s).lookup m.key).getD 0).toNat
def single (j : ℕ) : ℤ := let n := (S.numbers s).headD 0; if S.limbs then if j = 0 then n % 2 ^ 48 else n / 2 ^ 48 else n
/-- The place of an entry in an array of this shape. -/
def place : (shape l : List ℕ) → ℕ | _ :: shape, i :: l => i * shape.prod + place shape l | _, _ => 0
def order (shape l : List ℕ) : ℕ := if S.dealt then l.headD 0 % 8 * (shape.prod / 8) + l.headD 0 / 8 else place shape l
@[noinline] def table (shape : List ℕ) (a : Array ℤ) (j : ℕ) (l : List ℕ) : ℤ := if List.Forall₂ (· < ·) l shape then a.getD (S.keys.length * S.order shape l + j) 0 else 0
def due (j : ℕ) : List ℕ → ℤ := if bare s then fun _ => S.single s j else S.table (S.axes.flatten.map (S.live s)) (S.numbers s).toArray j
def name (k j : ℕ) : Nm := ⟨.data, 0, s!"spec/{k}/due{j}"⟩
def data (k : ℕ) : Data := if bare s then [] else let shape := S.axes.flatten.map (S.live s); let a := (S.numbers s).toArray
  (List.range S.keys.length).map fun j => (name k j, tops S.vars, S.table shape a j)
def lit : List Ex := S.under.map (fun q => word q.1 q.2) ++ S.masks.map (·.on)
end
def rules (k : ℕ) (gate : Ex) : Rules := let counts := if bare s then [] else (S.counted.zip s).map fun q => gate * ((Views.grains q.1).ex - .num q.2)
  { zero := counts ++ S.keys.zipIdx.map fun q => times S.lit (gate * (.leaf ⟨.weight, S.layer, q.1⟩ S.ixs - if bare s then .num (S.single s q.2) else .leaf (name k q.2) (Nemotron.each S.vars))) }
/-- **The masks count as the value says, and the live entries are its numbers.** -/
def Pinned (w : Tensors) : Prop := (¬bare s → ∀ q ∈ S.counted.zip s, prime ∣ (Views.grains q.1).val w - q.2) ∧
  ∀ q ∈ S.keys.zipIdx, ∀ e, Ok e → (∀ b ∈ S.lit, b.val (ofWeights w) e = 1) → (bare s → |S.single s q.2| ≤ 2 ^ 126) → w S.layer q.1 (vals e S.ixs) = S.due s q.2 (S.vars.map e)
omit [Depth] in
/-- One number, which a sample takes as a word of its line. -/
def level : Bool := bare s ∧ (S.ahead = [] ∨ S.axes = [] ∧ ¬(S.keys.headD "").startsWith "model")
omit [Depth] in
/-- Untrusted: the other tensors. -/
def sample : List (Nm × (List ℕ → ℤ)) := let shape := S.axes.flatten.map (S.live s); let a := (S.numbers s).toArray
  if S.level s ∨ S.ahead ≠ [] ∧ S.axes ≠ [] then [] else S.keys.zipIdx.map fun q => (⟨.weight, S.layer, q.1⟩, fun l => if bare s then S.single s q.2 else S.table shape a q.2 (if S.joined then l.headD 0 / 64 :: l.headD 0 % 64 :: l.tail else l))
end Spot
omit [Depth] in
def oneWord (i : ℕ) (key : String) (bits : ℕ) (least : ℤ := 0) : Spot := { layer := i, keys := if bits ≤ 48 then [key] else [key ++ "/low", key ++ "/high"], least, most := 2 ^ bits - 1, ahead := [0], limbs := 48 < bits }
omit [Depth] in
def masked (ms : List Mask) (more : List Var := []) : List (Var × Option Mask) := ms.map (fun m => (m.axis, some m)) ++ more.map (·, none)
omit [Depth] in
/-- The words of the groups of neurons: scales of gates, factors behind them, and curves. -/
def grouped (i : ℕ) (head half loud : String) (bits : ℕ) (ms : List Mask) : List (String × Spot) := let x key least most (more : List Var) : String × Spot :=
    (half ++ key, { layer := i, keys := [head ++ half ++ key], least, most, axes := masked ms :: more.map (masked [] [·]), joined := ms.length = 2 })
  [x "times" 0 95 [], x loud 0 (2 ^ bits - 1) [], x "silu" (-2 ^ 24) (2 ^ 24 - 1) [Ints.three, Ints.planeAxis]]
section
variable (K : Views.Kit) (i : ℕ)
open Views (raw)
open Sized (queryMask headMask) in
def intsSpots : List (String × Spot) := let x key bits axes : String × Spot := (key, { layer := i, keys := ["words/" ++ key], least := 0, most := 2 ^ (bits : ℕ) - 1, axes }); let pairs := masked [] [Llama.cA]
  [("boost", 22), ("weight", 22), ("keep", 22), ("inner_eps", 90), ("outer_eps", 90), ("gain", 44)].map (fun q => (q.1, oneWord i ("ints/" ++ q.1) q.2)) ++
  [x "q" 16 [masked [queryMask, headMask], pairs], x "k" 16 [masked [headMask], pairs], x "o" 44 [masked [queryMask, headMask]]] ++
  grouped i "words/" "" "counts" 22 (raw K.ints (Sized.denseMask i)) ++ grouped i "words/" "routed_" "counts" 22 (raw K.ints Sized.groupMask)
def superSpots : List (String × Spot) := let m := Views.mask K.super K.pick; let x kind key least most axes : String × Spot := (key, { layer := 256 + i, keys := [key], least, most, axes := [axes], under := [(i, Super.Hybrid.key kind)] })
  [x "state_space" "step_scale" (-31) 31 (masked (m 1 ++ m 2)), x "state_space" "floor" 0 9 (masked (m 1 ++ m 2)), x "state_space" "z_scale" (-64) 64 (masked (m 1 ++ m 2) [⟨63, 10⟩]),
   x "experts" "router_scale" (-128) 127 ((Axis.home, none) :: masked (m 6)), x "experts" "expert_scale" (-640) 640 ((Axis.home, none) :: masked (m 6)), x "experts" "shared_down_scale" (-3900) 3900 (masked [wide])] ++
  [("narrow", "out", 256), ("wide", "wide_out", 4096), ("attention", "o", 256), ("experts", "shared_down", 256)].flatMap fun q : String × String × ℤ =>
    [x q.1 (q.2.1 ++ "_keep") (-q.2.2) q.2.2 (masked [] [Super.Axis.eighth]), x q.1 (q.2.1 ++ "_least") 0 (2 ^ 22) (masked [] [Super.Axis.eighth])]
open Broad (headMask) in
def wideSpots : List (String × Spot) := let _ := Broad.rooms; let x key bits axes : String × Spot := (key, { layer := i, keys := ["wide/words/" ++ key], least := 0, most := 2 ^ (bits : ℕ) - 1, axes, dealt := key ∈ ["bias", "bonus"] }); let heads := masked [headMask] [Wide.yA]
  (Broad.singles 1).map (fun q => (q.1, oneWord i ("wide/ints/" ++ q.1) q.2)) ++
  [x "o" 44 [heads], x "join" 22 [heads, masked [] [Wide.partner]], x "bias" 46 [masked [Broad.expertMask]], x "bonus" 22 [masked [Broad.expertMask]], x "rule" 38 [masked [] [Ints.eight], masked [] [Broad.rank]]] ++
  ["q", "k"].flatMap (fun k => [x k 16 [heads, masked [] [Llama.cA]], x (k ++ "_weights") 22 [heads, masked [] [Llama.pA, Llama.cA]], x (k ++ "_together") 1 [heads, masked [{ headMask with axis := Broad.hB }] [Broad.yB]]]) ++
  grouped i "wide/words/" "" "loudness" 11 (raw K.broad (Broad.denseMask i)) ++ grouped i "wide/words/" "routed_" "loudness" 11 [Broad.groupMask]
omit [Depth] in
def modelSpots : List (String × Spot) := let pairs := [masked [] [Llama.cA]]
  [("model/gain", oneWord 0 "model/gain" 7), ("start/ints/outer_eps", oneWord 0 "ints/outer_eps" 90), ("start/ints/gain", oneWord 0 "ints/gain" 44),
   ("model/ints/turn", { layer := 0, keys := ["words/within_cos", "words/within_sin"], least := -2 ^ 47, most := 2 ^ 47 - 1, ahead := [1], axes := pairs }),
   ("model/ints/amplitude", { layer := 0, keys := ["words/span_cos"], least := 2 ^ 31, most := 2 ^ 46 - 1, ahead := [0], axes := pairs }),
   ("model/super/start_epsilon", oneWord 0 "model/super/start_epsilon" 69), ("model/super/group_epsilon", oneWord 0 "model/super/group_epsilon" 33 (2 ^ 20)),
   ("start/wide/outer_eps", oneWord 0 "wide/ints/outer_eps" 90), ("start/wide/gain", oneWord 0 "wide/ints/gain" 44), ("start/wide/outer_floor", oneWord 0 "wide/ints/outer_floor" 34)]
def spots : List (String × Spot) := let own (F : String) (l : List (String × Spot)) := l.map fun q => (F ++ q.1, q.2)
  if i = 0 then modelSpots else own "ints/" (intsSpots K i) ++ (own "super/" (superSpots K i) ++ own "wide/" (wideSpots K i))
def spotAt (p : Place) : Option Spot := (spots K p.layer).lookup p.key
/-- **A public value is held by equality.** -/
@[noinline] def pin : Lever where
  name := "pin"
  rules k p s gate := (spotAt K p).elim {} (·.rules s k gate)
  data k p s := (spotAt K p).elim [] (·.data s k)
  sample p s := (spotAt K p).elim [] (·.sample s)
  Means p s w := ∀ S ∈ spotAt K p, S.Pinned s w
end
end Levers
def levers [Depth] (D : Llama.Dial) : List Lever := [Levers.tokens, Levers.pin (Views.kit D)]
end KL.Menu
