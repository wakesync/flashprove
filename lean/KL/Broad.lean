-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Broad.lean: a layer of the family wide at a model's own sizes, and its rules (functions/menu/broad.py; after Wide and MenuInts). -/
import KL.MenuInts
import KL.WideRules
namespace KL.Broad
open Finset Spec KL.Ints Nemotron
open Llama (pA cA member atStart pastStart angle shares)
open Sized (folded channel dense group line still swap coded)
open Wide (yA partner apart keysApart leader sigmoidAt fineSigmoid fineExp best choice ranks nears hot)

/-- The norms' outputs suit the usual width, or a half, a quarter or an eighth of it. -/
inductive Aim | whole | half | quarter | eighth
def Aim.of : ℕ → Aim | 1 => half | 2 => quarter | 3 => eighth | _ => whole
/-- An eighth of the output's length at a layer's end and within it, further bits of the shift, and the widths of the excess. -/
def Aim.far : Aim → ℤ | whole => 13824 | half => 9728 | quarter => 6912 | eighth => 4864
def Aim.near : Aim → ℤ | whole => 15360 | half => 10752 | quarter => 7680 | eighth => 5376
def Aim.more : Aim → ℕ | whole | half => 0 | _ => 1
def Aim.spill : Aim → ℕ × ℕ | whole | half => (7, 8) | quarter => (6, 7) | eighth => (5, 7)
def Aim.outer (a : Aim) (i : ℕ) : Ints.Norm := let s := if i = 0 then 24 else 39 + a.more; { Wide.outer i with target := 8 * a.far * 2 ^ s, shift := s, excess := a.spill.1, floorBits := 34 }
def Aim.inner (a : Aim) : Ints.Norm := { Wide.inner with target := 8 * a.near * 2 ^ (37 + a.more), shift := 37 + a.more, excess := a.spill.2, floorBits := 34 }
theorem Aim.every {P : ℕ → Ints.Norm → Prop} (a : Aim) (i) (h : P 0 (a.outer 0) ∧ ∀ i, P (i + 1) (a.outer 1)) : P i (a.outer i) := by cases i; exacts [h.1, h.2 _]
theorem Aim.within (a : Aim) : (4864 ≤ a.far ∧ a.far ≤ 13824) ∧ 5376 ≤ a.near ∧ a.near ≤ 15360 := by cases a <;> decide
/-- Also the last pair of heads, expert and chosen rank. -/
class Shape extends Sized.Shape where
  (p e k : ℕ)
  aim : Aim := .whole
@[reducible] def rooms : Shape := {c := 8191, g := 0, h := 0, n := 255, r := 63, p := 63, e := 255, k := 7}
@[reducible] def Aim.rooms (aim : Aim) : Shape := { Broad.rooms with aim }
variable [Z : Shape]
def Shape.ok : Prop := Z.c < 8192 ∧ Z.n < 256 ∧ Z.r < 64 ∧ Z.p < 64 ∧ Z.e < 256 ∧ Z.k < 8
def outer (i : ℕ) : Ints.Norm := { Z.aim.outer i with width := Z.c + 1 }
def inner : Ints.Norm := { Z.aim.inner with width := Z.c + 1 }

/-! ## The function. Layer 0 has the model's words. -/
/-- A head is (h, parity), and a coordinate in it (p, c). -/
def overHeads (f : ℕ → ℕ → ℕ → ℕ → ℤ) : ℤ := ∑ h ∈ range (Z.p + 1), ∑ y ∈ range 2, ∑ p ∈ range 2, ∑ c ∈ range 64, f h y p c
def squared (y : ℕ → ℤ) : ℤ := ∑ c ∈ range (Z.c + 1), y c * y c
section
variable (m w : Ints.Layer) (X : ℕ → Ints.Row)
/-- Some channels read as the constant 512. -/
def input (n : ℕ → ℤ) (c : ℕ) : ℤ := if m "live/last" [c] = 1 then 512 + 1024 else n c
def lit (kind : String) : ℤ := w ("mask/wide/" ++ kind) [0]
def sums (key : String) (t : ℕ) (l : List ℕ) : ℤ :=
  if key ≠ "q" ∧ t = 0 then w ("first_" ++ key) l else line codeFinest (input m fun c => (X t).code c / 8) fun k => w key (l ++ k)
def squares (key : String) (t g z : ℕ) : ℤ := overHeads fun h y p c =>
  w ("words/" ++ key ++ "_together") [g, z, h, y] * w ("words/" ++ key ++ "_weights") [h, y, p, c] * sums m w X key t [h, y, p, c] * sums m w X key t [h, y, p, c]
def ratio (key : String) (squares : ℤ) : ℤ := word w ("words/" ++ key ++ "_target") / (Int.sqrt (squares + word w ("words/" ++ key ++ "_eps")) + 1)
/-- A further norm, or a plain number. -/
def factor (key : String) (squares : ℤ) : ℤ := lit w key * ratio w key squares + word w ("words/plain_" ++ key)
def turn (key : String) (t y c : ℕ) : ℤ := ∑ a ∈ range 2, w "words/pick" [a] * m key [t, a, y, c]
def rotated (key : String) (t h y p c : ℕ) : ℤ :=
  let x p := factor w key (squares m w X key t h y) * sums m w X key t [h, y, p, c]
  w ("words/" ++ key) [h, y, c] * ((turn m w "words/cos" t y c + word w "words/still") * x p + turn m w "words/sin" t y c * if p = 0 then -x 1 else x 0)
def turned (key : String) (t h y p c : ℕ) : ℤ := round (rotated m w X key t h y p c) 31
def value (t h y p c : ℕ) : ℤ := clamp (round (sums m w X "v" t [h, y, p, c]) 8 + 2 ^ 14) 9 6 - 2 ^ 14
def score (t h y r : ℕ) : ℤ := ∑ z ∈ range 2, w "words/join" [h, y, z] * ∑ p ∈ range 2, ∑ c ∈ range 64, turned m w X "q" t h z p c * turned m w X "k" r h z p c -
  w "words/far" [t / 32 - r / 32, 32 + t % 32 - r % 32]
variable [Reach]
def output (key : String) (t d : ℕ) : ℤ := overHeads fun h y p c => attend (w "words/o" [h, y]) (score m w X t h y) (value m w X · h y p c) t * w key [d, h, y, p, c]
def middle (t c : ℕ) : ℤ := (X t).carry * sixteenths ((X t).code c) + factor w "o" (squared (output m w X "second_o" t)) * output m w X "o" t c
end

/-- Experts are listed card by card within a place, and numbered as in the room. -/
def number (e : ℕ) : ℤ := e % 8 * 32 + e / 8
section
variable (w : Ints.Layer) (logit : ℕ → ℤ)
def gap (e : ℕ) : ℤ := largest (fun x => 256 * logit x - number x) Z.e - (256 * logit e - number e)
def lifted (e : ℕ) : ℤ := 256 * (largest logit Z.e - word w "words/lift") - gap logit e
def sigmoidOf (e : ℕ) : ℤ := (sigmoid.finer 8).value (share.finer 8) (lifted w logit e)
def powerOf (e : ℕ) : ℤ := (exp.finer 18).value (coarse.finer 18) (gap logit e) * (exp.finer 18).value (fine.finer 18) (gap logit e)
def keyOf (e : ℕ) : ℤ := (word w "words/by_sigmoid" * sigmoidOf w logit e + w "words/bonus" [e]) * 2 ^ 51 - gap logit e
/-- The expert whose key r others exceed. -/
def ranked (r : ℕ) : ℕ := first (fun e => if #{x ∈ range (Z.e + 1) | keyOf w logit e < keyOf w logit x} = r then 1 else 0) Z.e
def level (r : ℕ) : ℤ := lifted w logit (ranked w logit r) / 2 ^ 24
def near (l r : ℕ) : ℤ := if 49 * level w logit l ≤ 50 * level w logit r ∨ 50 * level w logit l ≤ 49 * level w logit r then 1 else 0
def mark (r : ℕ) : ℤ := w "words/rule" [0, r] + w "words/rule" [1, r] * sigmoidOf w logit (ranked w logit r) + w "words/rule" [2, r] * powerOf logit (ranked w logit r)
def total (r : ℕ) : ℤ := w "words/rule" [3, r] + w "words/rule" [4, r] * ∑ e ∈ range (Z.e + 1), powerOf logit e + w "words/rule" [5, r] * ∑ k ∈ range 8, mark w logit k +
  w "words/rule" [6, r] * if r < 2 then ∑ k ∈ range (8 - r), near w logit r (r + k) * powerOf logit (ranked w logit (r + k)) else 0
def given (r : ℕ) : ℤ := 2 ^ 32 * mark w logit r / total w logit r
end

section
variable (m w : Ints.Layer) (code : ℕ → ℤ)
def logit (e : ℕ) : ℤ := ∑ c ∈ range (Z.c + 1), sixteenths (code c) * w "router" [e, c] + (w "words/bias" [e] - 2 ^ 41)
def shared (c : ℕ) : ℤ := round (sigmoid.value share (largest (logit w code) Z.e) * sixteenths (code c)) 15 + 1024
def hidden (name : String) (under : List ℕ) (n : ℕ → ℤ) (g j : ℕ) : ℤ :=
  neuron w name g (line codeFine (input m n) fun k => w (name ++ "gate") (under ++ g :: j :: k)) (line codeFine (input m n) fun k => w (name ++ "up") (under ++ g :: j :: k))
def second (c : ℕ) : ℤ := ∑ g ∈ range (Z.n + 1), ∑ j ∈ range 128, hidden m w "" [] (code · / 8) g j * w "second_down" [c, g, j]
def plain (c : ℕ) : ℤ := ∑ g ∈ range (Z.n + 1), ∑ j ∈ range 128, w "words/loudness" [g] * hidden m w "" [] (code · / 8) g j * w "down" [c, g, j]
def routed (c : ℕ) : ℤ := ∑ r ∈ range (Z.k + 1), let x := ranked w (logit w code) r
  given w (logit w code) r * ∑ g ∈ range (Z.r + 1), ∑ j ∈ range 128, w "words/routed_loudness" [g] * hidden m w "routed_" [x] (shared w code) g j * w "routed_down" [x, c, g, j]
end
section
variable (m w : Ints.Layer) (X : ℕ → Ints.Row)
variable [Reach] in
def ending (t c : ℕ) : ℤ := let code := inner.code w (middle m w X t)
  word w "words/keep" * middle m w X t c + lit w "o" * (word w "words/aside" * output m w X "second_o" t c) + factor w "down" (squared (second m w code)) * plain m w code c + lit w "experts" * routed m w code c
def start (u : ℕ → ℤ) : Ints.Row := (outer 0).row m u
def step [Reach] (t : ℕ) : Ints.Row := (outer 1).row w (ending m w X t)
end

/-! ## The rules at these sizes -/
@[simps] def hA : Var := ⟨Z.p, 170⟩
@[simps] def hB : Var := ⟨Z.p, 171⟩
@[simps] def yB : Var := ⟨1, 172⟩
@[simps] def expert : Var := ⟨Z.e, 173⟩
@[simps] def chosen : Var := ⟨Z.k, 174⟩
@[simps] def angles : Var := ⟨1, 175⟩
@[simps] def rank : Var := ⟨7, 176⟩
@[simps] def other : Var := ⟨7, 177⟩
@[simps] def every : Var := ⟨255, 178⟩
@[simps] def groups : Var := ⟨63, 179⟩
abbrev H : List Var := [hA, yA]
abbrev Q : List Var := [hA, yA, pA, cA]
variable [Reach] (B : Batch) (i : ℕ)
def switch (kind : String) : Ex := weight i ("mask/wide/" ++ kind) [.num 0]
/-- The switch of a layer, or of the family. -/
def awake : Ex := switch i (if i = 0 then "family" else "block")
def last : Ex := weight 0 "live/last" (each [channel])
def features (key : String) (forms : Ex) : Ex := held i key (tok B [two, channel]) - ((1 - last) * forms + last * (is two 0 * 48 + is two 1 * 64))
def lineOf (features : Ex) (key : String) (f : Var) (us : List Var) : Ex := (features * weight i key (each (us ++ [f, channel]))).sums [f, channel]
def sumsOf (key : String) : Ex :=
  let y := lineOf i (held (i - 1) "stream/features" (tok B [three, channel])) key three Q
  if key = "q" then y else pastStart B * y + atStart B * weight i ("first_" ++ key) (each Q)
def onChannels (key : String) : Ex := held i key (tok B [channel])
def squaresOf (key : String) : Ex := let on := [hB, yB, pA, cA]; let y := held i (key ++ "/sum") (tok B on)
  (weight i ("words/" ++ key ++ "_together") (each [hA, yA, hB, yB]) * weight i ("words/" ++ key ++ "_weights") (each on) * y * y).sums on
def squaredOf (key : String) : Ex := .sum channel (onChannels B i key * onChannels B i key)
/-- The words of a further norm. -/
def normed (key : String) (on : List Var) (squares : Ex) : Rules := let r := Ints.cell i (key ++ "/roots") (tok B on); let t := Ints.cell i (key ++ "/factors") (tok B on); let root := r.number 0 51
  { bits := [(r, 155), (t, 122)]
    zero := [root * root + r.number 51 52 - squares - wordOf i ("words/" ++ key ++ "_eps"), r.number 51 52 + r.number 103 52 - 2 * root,
      t.number 0 20 * (root + 1) + t.number 20 51 - wordOf i ("words/" ++ key ++ "_target"), t.number 20 51 + t.number 71 51 + 1 - (root + 1)] }
def factorOf (key : String) (on : List Var) : Ex := switch i key * (Ints.cell i (key ++ "/factors") (tok B on)).number 0 20 + wordOf i ("words/plain_" ++ key)
def turnOf (key : String) : Ex := .sum angles (weight i "words/pick" (each [angles]) * angle B 0 key [angles, yA, cA])
def turnedOf (key : String) : Ex :=
  let y p := factorOf B i key H * held i (key ++ "/sum") (tok B H ++ [p, .on [cA]])
  weight i ("words/" ++ key) (each [hA, yA, cA]) * ((turnOf B i "words/cos" + wordOf i "words/still" * still B) * y (.on [pA]) + turnOf B i "words/sin" * (is pA 1 * y (.num 0) - is pA 0 * y (.num 1)))
def queryTable : Tab := queries B i Q 31 (turnedOf B i "q")
def keyTable : Tab := keys B i Q 31 (turnedOf B i "k") (sumsOf B i "v")
def project : Rules := {zero := [held i "q/sum" (tok B Q) - sumsOf B i "q", held i "k/sum" (tok B Q) - sumsOf B i "k", held i "v" (tok B Q) - ((keyTable B i).cell.number 39 15 - pow2 14)]}
def scoreOf : Ex := letI := folded B; let on := [hA, partner, pA, cA]
  .sum partner (weight i "words/join" (each [hA, yA, partner]) * (triangle B * (held i "q" (tok B on) * held i "k" (earlier B on)).sums [pA, cA]).sums [B.span, Axis.keyspan B]) -
  (datum "wide/distance" [Axis.tile B, apart Reach.spans] * (1 - datum "spare" [Axis.tile B]) * .tie ((var keysApart).add (var Axis.key)) (shift 32 pos) * weight i "words/far" (each [apart Reach.spans, keysApart])).sums [apart Reach.spans, keysApart]
def outputOf (key : String) : Ex := ((held i "o/value" (tok B Q) + 128) * weight i key (each (channel :: Q))).sums Q

def routedInner : Tab := (inner.inner B i (sigmoidAt.form (shares B i) share)).as (swap i)
def picks (r x : Var) : Ex := (hot B i "picks" r x).plane 0
def lines : Tab := let t := Ints.cell i "lines" (tok B [expert]); let argument := fineExp.argument t
  tab t 252 [] ((256 * (best B i - held i "logits" t.ixs) + datum "wide/number" [expert] - (choice B i).number 0 8 - argument) :: t.plane 155 * (pow2 40 - 1 - t.number 114 40) ::
    (256 * (best B i - wordOf i "words/lift") - (argument + fineSigmoid.argument t)) ::
    ((wordOf i "words/by_sigmoid" * fineSigmoid.form t (share.finer 8) + weight i "words/bonus" (each [expert])) * pow2 51 - (ranks B i (.num 7)).number 0 66 -
      (argument + t.number 186 66 - pow2 51 - pow2 65)) :: (fineSigmoid.rules t ++ fineExp.rules t))
def ranking : Rules :=
  let t := (lines B i).cell; let r := ranks B i (.on [rank]); let picked := picks B i rank expert; let power := held i "powers" t.ixs
  let level := t.number 24 16 + pow2 16 * (t.plane 40 + t.number 42 12 - t.plane 41 - t.number 54 12) - pow2 15 + pow2 30
  let margin := Ex.upTo 7 (fun o => .upTo (o + 1) (is rank ·) * ((ranks B i (.num o)).number 0 66 + 1)) + pow2 65; let past := 8 * pow2 66
  { bits := [(r, 156), (shares B i, 102), (choice B i, 8), (hot B i "picks" rank every, 1)]
    zero := (.sum every (picks B i rank every) - 1) :: (.sum expert picked - 1) :: (.sum expert (t.plane 155) - 1) :: (.sum rank picked - t.plane 251) ::
      (.sum expert (picked * (t.number 186 66 + past * (fineSigmoid.form t (share.finer 8) + pow2 12 * level))) - margin - past * (r.number 66 12 + pow2 12 * r.number 78 31)) ::
      (power - fineExp.form t (coarse.finer 18) * fineExp.form t (fine.finer 18)) :: (.sum expert (picked * power) - r.number 109 23) ::
      (held i "logits" t.ixs - (.sum channel (inner.innerX B i * weight i "router" (each [expert, channel])) + (weight i "words/bias" (each [expert]) - pow2 41))) :: sigmoidAt.rules (shares B i) }
def parts (r : Var) : Cell := Ints.cell i "shares" (tok B [r])
def sharing : Rules :=
  let r := ranks B i (.on [rank]); let s := parts B i rank; let n := nears B i (.on [leader]) (.on [other]); let signed x := (ranks B i x).number 78 31 - pow2 30
  let upper := Ex.sum rank (.tie (var rank) (var leader) * signed (.on [rank])); let lower := signed (.on [other]); let either := 2 * n.plane 80 - n.plane 39 - n.plane 79
  let rule k := weight i "words/rule" [.num k, .on [rank]]; let total := s.number 16 56 + s.number 72 56 + 1
  { bits := [(n, 81), (s, 128)]
    zero := [pow2 39 + 50 * lower - 49 * upper - n.number 0 40, pow2 39 + 49 * lower - 50 * upper - n.number 40 40, either * (either - 1),
      rule 0 + rule 1 * r.number 66 12 + rule 2 * r.number 109 23 - r.number 132 24,
      rule 3 + rule 4 * .sum expert (held i "powers" (tok B [expert])) + rule 5 * .sum rank (r.number 132 24) +
        rule 6 * (.upTo 2 fun l => is rank l * .upTo (8 - l) fun k => (nears B i (.num l) (.num (l + k))).plane 80 * (ranks B i (.num (l + k))).number 109 23) - total,
      s.number 0 16 * total + (s.number 16 56 - pow2 32 * r.number 132 24), held i "given" (tok B [chosen]) - (parts B i chosen).number 0 16] }
def plainSum (key : String) : Ex := lineOf i (held i "inner/features" (tok B [two, channel])) key two [dense, member]
def routedSum (key : String) : Ex := .sum expert (picks B i chosen expert * lineOf i (held i "routed/features" (tok B [two, channel])) key two [expert, group, member])
def plainTable : Tab := neurons B i "" (.on [dense]) (.on [member]) (plainSum B i "gate")
def onRouted (key : String) : Ex := held i ("routed_" ++ key) (tok B [chosen, group, member])
/-- Ints.neurons, for each chosen rank. -/
def routedTable : Tab :=
  let t := Ints.cell i "routed_neurons" (tok B [chosen, group, member]); let on := onRouted B i
  let coef f k := weight i "words/routed_silu" [.on [group], .num f, .num k]
  let form f := coef f 0 + .upTo 42 fun k => coef f (k + 1) * t.plane k
  tab t 64 (["a", "b", "s", "h"].map ("routed_" ++ ·)) ((96 * (1 * on "gate_sums") - (1 + weight i "words/routed_times" (each [group])) * stepValue t 28 stages) ::
    (on "a" - form 0) :: (on "b" - form 1) :: (on "s" - (on "a" * on "b" + form 2)) ::
    (pow2 22 * on "h" - (on "s" * on "u" + pow2 21 - t.number 42 22)) :: stepRules t 28 stages) [whole i "routed_h" t.ixs]
def routing : Rules := .all [(routedInner B i).own, (lines B i).own, (routedTable B i).own, ranking B i, sharing B i,
  {zero := [features B i "routed/features" (coded B i "routed/inner" (inner.shift + 14 + inner.excess + 1 + 15)), onRouted B i "gate_sums" - routedSum B i "routed_gate", onRouted B i "u" - routedSum B i "routed_up"]}]
/-- A sum over the live entries, where there may be none. -/
def among (j : ℕ) (mask : String) (v : Var) (x : Ex) : Ex := .sum v (weight j ("mask/" ++ mask ++ "*") (each [v]) * x)
def routedOf : Ex := among i "wide/chosen" rank (held i "given" (tok B [rank]) * among 0 "wide_expert" every (picks B i rank every * among 0 "wide_group" groups (.sum member
  (weight i "words/routed_loudness" (each [groups]) * held i "routed_h" (tok B [rank, groups, member]) * weight i "routed_down" (each [every, channel, groups, member])))))
def onDense : Ex := held i "h" (tok B [dense, member])
def block : Rules := {zero := [
  onChannels B i "middle" - (awake (i - 1) * held (i - 1) "carry" (tok B []) * onChannels B (i - 1) "stream/x" + factorOf B i "o" [] * outputOf B i "o"),
  features B i "inner/features" (switch i "plain" * coded B i "inner" (inner.shift + 3) + switch i "experts" * coded B i "routed/inner" (inner.shift + 3)), held i "u" (tok B [dense, member]) - plainSum B i "up",
  onChannels B i "end" - (wordOf i "words/keep" * onChannels B i "middle" + switch i "o" * (wordOf i "words/aside" * onChannels B i "second_o/sums") +
    factorOf B i "down" [] * (weight i "words/loudness" (each [dense]) * onDense B i * weight i "down" (each [channel, dense, member])).sums [dense, member] + switch i "experts" * routedOf B i)]}
/-- The kinds q, k, o and down. -/
def further (key : String) : Rules := if key ∈ ["q", "k"] then normed B i key H (squaresOf B i key) else let y := "second_" ++ key ++ "/sums"
  .all [normed B i key [] (squaredOf B i y), {zero := [onChannels B i y - if key = "o" then outputOf B i "second_o" else (onDense B i * weight i "second_down" (each [channel, dense, member])).sums [dense, member]]}]
def data : Data := letI := folded B; [(⟨.data, 0, "wide/number"⟩, [255], fun l => number (l.getD 0 0)),
  (⟨.data, 0, "wide/distance"⟩, tops [Axis.tile B, apart Reach.spans], fun l => if l.getD 1 0 = tileRow (l.getD 0 0) - tileColumn (l.getD 0 0) then 1 else 0)]
/-- The norm, without the stream's bits and x. -/
def closing : Rules := let R := (outer i).outer B i (Sized.source i); { R with zero := R.zero.eraseIdx 12, bits := R.bits.take 3 }
def tables : List Tab := letI := folded B; (outer i).rest B i (Sized.source i) :: if i = 0 then [] else [queryTable B i, keyTable B i, scoreTable B i H (scoreOf B i), outputRest B i H [pA, cA], plainTable B i]
def layer : Rules := letI := folded B; .all (closing B i :: if i = 0 then [] else [(queryTable B i).own, (keyTable B i).own, project B i, attention B i H [pA, cA] Q (scoreOf B i), inner.words B i "middle" 0, (plainTable B i).own, block B i])
end KL.Broad
