-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuInts.lean: a layer of the integer family at a model's own sizes, and its rules (functions/menu/integer.py; after Llama). -/
import KL.LlamaRules
import KL.SpecMask
namespace KL.Sized
open Finset Spec KL.Ints Nemotron
open Llama (Dial turnBits soft attended pA cA member atStart pastStart angle sigmoidAt shares spare position)

/-- The last channel, query, key head, group of neurons and group of an expert's neurons. -/
class Shape where
  (c g h n r : ℕ)
@[reducible, simps] def rooms : Shape := ⟨8191, 15, 31, 255, 127⟩
@[reducible] def folded (B : Batch) : Fold := ⟨true, B.spans / 2⟩
abbrev Halved [Reach] (B : Batch) := @Folds _ (folded B) B
abbrev tiles [Reach] (B : Batch) : Data := @tileData _ (folded B) B
variable [Z : Shape]
def Shape.ok : Prop := Z.c < 8192 ∧ Z.g < 16 ∧ Z.h < 32 ∧ Z.n < 256 ∧ Z.r < 128
def outer (i : ℕ) : Ints.Norm := { Llama.outer (if i = 0 then 0 else 2) with width := Z.c + 1 }
def inner : Ints.Norm := { Llama.inner with width := Z.c + 1 }

/-! ## The function. Layer 0 has the model's words. -/
def line (code : Code) (n : ℕ → ℤ) (w : List ℕ → ℤ) : ℤ := ∑ j ∈ range code.length, ∑ c ∈ range (Z.c + 1), code.feature (n c) j * w [j, c]
section
variable (m w : Ints.Layer) (X : ℕ → Ints.Row)
def sums (key : String) (t : ℕ) (l : List ℕ) : ℤ := line codeFinest (fun c => (X t).code c / 8) fun k => w key (l ++ k)
def opened (key : String) (t : ℕ) (l : List ℕ) : ℤ := if t = 0 then w ("first_" ++ key) l else sums w X key t l
/-- A layer that doesn't turn keeps y. -/
def rotated (t : ℕ) (y : ℕ → ℤ) (p c : ℕ) : ℤ := let u := word w "words/turns"; (u * m "words/cos" [t, c] + (1 - u)) * y p + u * m "words/sin" [t, c] * if p = 0 then -y 1 else y 0
variable [Dial]
def query (t g h p c : ℕ) : ℤ := round (w "words/q" [g, h, c] * rotated m w t (fun p => sums w X "q" t [g, h, p, c]) p c) turnBits
def key (t h p c : ℕ) : ℤ := round (w "words/k" [h, c] * rotated m w t (fun p => opened w X "k" t [h, p, c]) p c) turnBits
def value (t h p c : ℕ) : ℤ := clamp (round (opened w X "v" t [h, p, c]) 8 + 2 ^ 14) 9 6 - 2 ^ 14
def score (t g h r : ℕ) : ℤ := word w "words/boost" * ∑ p ∈ range 2, ∑ c ∈ range 64, query m w X t g h p c * key m w X r h p c
variable [Reach] in
def middle (t c : ℕ) : ℤ := (X t).carry * sixteenths ((X t).code c) + word w "words/weight" *
  ∑ g ∈ range (Z.g + 1), ∑ h ∈ range (Z.h + 1), ∑ p ∈ range 2, ∑ k ∈ range 64, attended (w "words/o" [g, h]) (score m w X t g h) (value w X · h p k) t * w "o" [c, g, h, p, k]
def half (name : String) (groups : ℕ) (under : List ℕ) (n : ℕ → ℤ) (c : ℕ) : ℤ :=
  ∑ g ∈ range groups, ∑ j ∈ range 128, w ("words/" ++ name ++ "counts") [g] *
    neuron w name g (line codeFine n fun k => w (name ++ "gate") (under ++ g :: j :: k)) (line codeFine n fun k => w (name ++ "up") (under ++ g :: j :: k)) *
    w (name ++ "down") (under ++ [c, g, j])
/-- Experts that the model lacks never win. -/
def logit (code : ℕ → ℤ) (e : ℕ) : ℤ := if m "live/experts" [e] = 1 then ∑ c ∈ range (Z.c + 1), sixteenths (code c) * w "router" [e, c] else -2 ^ 50
def shared (code : ℕ → ℤ) (c : ℕ) : ℤ := round (sigmoid.value share (largest (logit m w code) 511) * sixteenths (code c)) 15 + 1024
def ending (V : ℕ → ℤ) (c : ℕ) : ℤ :=
  let code := inner.code w V
  word w "words/keep" * V c + half w "" (Z.n + 1) [] (code · / 8) c + w "mask/ints/experts" [0] * half w "routed_" (Z.r + 1) [first (logit m w code) 511] (shared m w code) c
def start (u : ℕ → ℤ) : Ints.Row := (outer 0).row m u
def step [Reach] (t : ℕ) : Ints.Row := (outer 1).row w (ending m w (middle m w X t))
end

/-! ## The rules at these sizes -/
@[simps] def channel : Var := ⟨Z.c, 6⟩
@[simps] def gA : Var := ⟨Z.g, 11⟩
@[simps] def hA : Var := ⟨Z.h, 12⟩
@[simps] def expert : Var := ⟨511, 15⟩
@[simps] def dense : Var := ⟨Z.n, 16⟩
@[simps] def group : Var := ⟨Z.r, 16⟩
@[simps] def groups : Var := ⟨127, 39⟩
variable [Reach] [Dial] (B : Batch) (i : ℕ)
open Reach (more)
def switch (key : String) : Ex := weight i ("mask/ints/" ++ key) [.num 0]
/-- The switch of a layer, or of the family. -/
def awake : Ex := switch i (if i = 0 then "family" else "block")
def live : Ex := weight 0 "live/experts" (each [expert])
def sumsOf (key : String) (on : List Var) : Ex := (held (i - 1) "stream/features" (tok B [three, channel]) * weight i key (each (on ++ [three, channel]))).sums [three, channel]
def openedOf (key : String) : Ex := pastStart B * sumsOf B i key [hA, pA, cA] + atStart B * weight i ("first_" ++ key) (each [hA, pA, cA])
def still : Ex := byPosition B B.own fun _ => 1
def turned (key : String) (H : List Var) : Ex :=
  let y p := held i (key ++ "/sum") (tok B H ++ [p, .on [cA]]); let u := wordOf i "words/turns"
  weight i ("words/" ++ key) (each (H ++ [cA])) * ((u * angle B 0 "words/cos" [cA] + (1 - u) * still B) * y (.on [pA]) + u * angle B 0 "words/sin" [cA] * (is pA 1 * y (.num 0) - is pA 0 * y (.num 1)))
def queryTable : Tab := queries B i [gA, hA, pA, cA] turnBits (turned B i "q" [gA, hA])
def keyTable : Tab := keys B i [hA, pA, cA] turnBits (turned B i "k" [hA]) (openedOf B i "v")
def project : Rules := {zero := [
  held i "q/sum" (tok B [gA, hA, pA, cA]) - sumsOf B i "q" [gA, hA, pA, cA], held i "k/sum" (tok B [hA, pA, cA]) - openedOf B i "k",
  held i "v" (tok B [hA, pA, cA]) - ((keyTable B i).cell.number (turnBits + 8) 15 - pow2 14)]}
def scoreOf : Ex := letI := folded B; wordOf i "words/boost" *
  (triangle B * held i "q" (tok B [gA, hA, pA, cA]) * held i "k" (earlier B [hA, pA, cA])).sums [B.span, Axis.keyspan B, pA, cA]
def scores : Tab := letI := folded B; Dial.cells.elim (scoreTable B i [gA, hA] (scoreOf B i)) fun c => (soft c (topBits i)).scores B i [gA, hA] (scoreOf B i)
def attends : Rules := letI := folded B; Dial.cells.elim (attention B i [gA, hA] [pA, cA] [hA, pA, cA] (scoreOf B i)) fun c =>
  (soft c (topBits i)).attention B i [gA, hA] [pA, cA] [hA, pA, cA] (scoreOf B i) (weight i "words/o" (each [gA, hA]))
def output : Ex := held i "middle" (tok B [channel]) - (awake (i - 1) * held (i - 1) "carry" (tok B []) * held (i - 1) "stream/x" (tok B [channel]) + wordOf i "words/weight" *
  ((held i "o/value" (tok B [gA, hA, pA, cA]) + 128) * weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA])
def choice : Cell := Ints.cell i "choice" (tok B [expert])
def picked (x : Ex) : Ex := .sum expert (live * (choice B i).plane 50 * x)
/-- Layers with experts have an inner table of their own. -/
def swap : Nm → Nm := Equiv.swap ⟨.cell, i, "inner"⟩ ⟨.cell, i, "routed/inner"⟩
def routedInner : Tab := (inner.inner B i (sigmoidAt.form (shares B i) share)).as (swap i)
def coded (table : String) (first : ℕ) : Ex := codeFine.rule two (Ints.cell i table (tok B [channel])) first
def router : Rules :=
  let hot := (choice B i).plane 50; let gap := (choice B i).number 0 50; let number := datum "number" [expert]
  let logits := Ex.sum channel (inner.innerX B i * weight i "router" (each [expert, channel]))
  { bits := [(shares B i, 98), (choice B i, 51)]
    zero := live * (hot * gap) :: (picked B i 1 - 1) :: live * (512 * (sigmoidAt.argument (shares B i) - logits) + number - picked B i number - gap) ::
      (held i "routed/features" (tok B [two, channel]) - coded B i "routed/inner" 67) :: sigmoidAt.rules (shares B i) }
def plainSum (key : String) : Ex := (held i "inner/features" (tok B [two, channel]) * weight i key (each [dense, member, two, channel])).sums [two, channel]
def routedSum (key : String) : Ex := picked B i ((held i "routed/features" (tok B [two, channel]) * weight i key (each [expert, group, member, two, channel])).sums [two, channel])
def down (name : String) (under : List Var) (g : Var) : Ex :=
  .sum member (weight i ("words/" ++ name ++ "counts") (each [g]) * held i (name ++ "h") (tok B [g, member]) * weight i (name ++ "down") (each (under ++ [channel, g, member])))
/-- A sum over the live groups of an expert's neurons, where there may be none. -/
def overGroups (x : Ex) : Ex := .sum groups (weight 0 "mask/routed0*" (each [groups]) * x)
def plainTable : Tab := neurons B i "" (.on [dense]) (.on [member]) (plainSum B i "gate")
def routedTable : Tab := neurons B i "routed_" (.on [group]) (.on [member]) (1 * held i "routed_gate_sums" (tok B [group, member]))
def routed : Rules := .all [router B i, {zero := [held i "routed_gate_sums" (tok B [group, member]) - routedSum B i "routed_gate", held i "routed_u" (tok B [group, member]) - routedSum B i "routed_up"]}]
def routing : Rules := .all [(routedInner B i).own, (routedTable B i).own, routed B i]
def numbers : Data := [(⟨.data, 0, "number"⟩, tops [expert], fun l => l.getD 0 0)]
def block : Rules := {zero := [output B i,
  held i "inner/features" (tok B [two, channel]) - (switch i "plain" * coded B i "inner" 32 + switch i "experts" * coded B i "routed/inner" 32), held i "u" (tok B [dense, member]) - plainSum B i "up",
  held i "end" (tok B [channel]) - (wordOf i "words/keep" * held i "middle" (tok B [channel]) + .sum dense (down B i "" [] dense) + switch i "experts" * picked B i (overGroups (down B i "routed_" [expert] groups)))]}
def source : String := if i = 0 then "embedded" else "end"
/-- The norm, without the stream's bits and x. -/
def closing : Rules := let R := (outer i).outer B i (source i); { R with zero := R.zero.eraseIdx 10, bits := R.bits.take 3 }
def tables : List Tab := letI := folded B; (outer i).rest B i (source i) :: if i = 0 then [] else [queryTable B i, keyTable B i, scores B i, outputRest B i [gA, hA] [pA, cA], plainTable B i]
def layer : Rules := .all (closing B i :: if i = 0 then [] else [(queryTable B i).own, (keyTable B i).own, project B i, attends B i, inner.words B i "middle" 0, (plainTable B i).own, block B i])
end KL.Sized
