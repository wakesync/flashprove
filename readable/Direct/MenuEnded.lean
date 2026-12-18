-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the ends of a class owe the schedule. -/
import Direct.MenuFamily
import Direct.BatchPlan
import Direct.HeadTold
import Direct.SafeguardMarks
import Direct.Twins.MenuSchedule
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model List
variable [Setting] [Booked]
/-- As Does, behind the tables and tensors with these numbers. -/
def Past {α} (ids : List ℕ) (m : RV α) (Q : α → Log → Prop) : Prop :=
  ∀ r n, Shaped r → (∀ i ∈ ids, i < n) → Gives (m r) n fun y n' => ∃ l, Steps r n l y.2 n' ∧ Q y.1 l
theorem Does.past {α ids} {m : RV α} {Q} (h : Does m Q) : Past ids m Q := fun r n s _ => h r n s
/-- The log plans no stage, says R, and names cells of layer i with these keys. -/
def Declared (H : Known) (keys : List String) (i : ℕ) (R : Known) (tabs : List Tab) (post : Known) (l : Log) : Prop :=
  (∀ v ∈ l, v.Inside) ∧ ∃ names, (names.Nodup ∧ ∀ n ∈ names, n.kind = .cell ∧ n.layer = i ∧ n.key ∈ keys) ∧ Tells H l names R tabs post
theorem Declared.of {H keys i R tabs post l c} {own : List String} (C : Clamps l c) (t : Tells H l (own.map (Ends.Model.cell · i)) R tabs post)
    (h : own.Nodup ∧ own ⊆ keys := by decide +kernel) : Declared H keys i R tabs post l :=
  ⟨C.inside, _, ⟨h.1.map fun _ _ e => congrArg (·.key) e, forall_mem_map.2 fun _ m => ⟨rfl, rfl, h.2 m⟩⟩, t⟩
def embedKeys := ["embedded", "dealt/embedded"]
def probeKeys := ["safeguard/sums", "view/x"]
def headingKeys := ["head/spread", "next0", "next1", "next2", "next3", "own_line", "safeguard/hits", "safeguard/clear", "safeguard/earlier",
  "safeguard/answer", "safeguard/named", "safeguard/verdict"]
def turnKeys := ["score", "noise", "margins", "noise#stored"]

variable [M : Outline] (E : Menu.Ends.V) (Q : Seating.V)
/-- The schedule's steps from the head's weights to the embedded tokens: the head, the marks of live channels, the tokens' lines. -/
def embedding (X : Marked.V) : RV ((Atom.V × Atom.V) × Atom.V) := do
  let head ← weight.V "head/lines"; let live ← StateT.lift (marking.V (channels.take 1) fun _ => true)
  let w ← weight.V "embedding/lines"; let y ← lines.V (M := E.outline) "embedded" X.hot w
  let y ← StateT.lift (E.storedBack y); pure ((head, live), y)
structure Heading where
  (next chosen logit allClear bits : Tensor.V)
/-- Those from the head's input to the verdict's bits. -/
def heading (X : Marked.V) (head : Atom.V) (inputs : Axes) (y : Atom.V) (sums : Grid.V) : RV Heading := do
  let V := embeddingLines; let input ← StateT.lift (E.storedThere y); let _ := E.outline
  let (next, hot) ← oneHot.V "next" V
  let gain : Atom.V ← StateT.lift (told.V "model/gain" []); let unused ← weight.V "head/unused"; let lacking := 2 ^ 31 * (unused : Tensor.V)
  let logits (w : Tensor.V) := (gain : Tensor.V) * Tensor.summed.V (input * w) inputs
  let line ← lines.V "own_line" hot head
  let chosen := logits line - Tensor.summed.V (hot * lacking) V; let logit := logits head - lacking
  let (allClear, excess) ← report.V Q X V 11 next chosen logit sums
  pure ⟨next, chosen, logit, allClear, ← spellBits.V Q excess wide⟩
def Heading.reveal (z : Heading) : Output.V := ⟨"reveal", 0, slot (M := E.outline), [], [("verdict", 0, z.bits)]⟩
def refusals (t : Grid.V) : Log := E.refused.map fun m =>
  .ruled (Tensor.on.V (Tensor.summed.V (Tensor.plane.V (Grid.field.V t "code") 0) channels - 2 ^ 20) m.tokens)
/-- The ends S, the name under which the layers read the embedded tokens, what steps hand on, and the rules that move tensors. -/
structure Ending where
  (S : Ends.Model) (source : Nm) (few : ℕ → Axis)
  (fit : Marked.V → Prop) (marked : Marked.V → Known) (kept : Atom.V × Atom.V → Prop) (held : Atom.V × Atom.V → Known)
  (sums : Grid.V → Prop) (summed : ℕ → Grid.V → Known) (heads : Marked.V → Heading → Known)
  (back there refusal : Known) (view : ℕ → Known)
def Ending.first (N : Ending) (x : Both) : Prop :=
  N.S.markRules.Hold x.W ∧ N.S.patternRules.Hold x.W ∧ (N.S.hotRules N.S.byCard "token0" "token1" "token2" "token3").Hold x.W
def Ending.embeds (N : Ending) (x : Both) : Prop :=
  x.Zero (N.S.stored embedded [.on [N.S.channel]] - N.S.atToken (N.S.weight "embedding/lines")) ∧ N.back x
def Ending.last (N : Ending) (x : Both) : Prop := let S := N.S; N.there x ∧ (S.hotRules S.cut "next0" "next1" "next2" "next3").Hold x.W ∧
  x.Zero (S.stored (Ends.Model.cell "own_line") [.on [S.input]] - S.atNext S.headLine) ∧ (reportRules S).Hold x.W ∧ (Behind.verdict S S.flag S.excess).Hold x.W
variable (B : Batch) [Seats B] (N : Ending) (H : Known) (G : Output.V → Prop) (T : Output.V → Tabs F → Arrays → Prop) (byte : Axis) (capped : ℕ → Spec.Ex)
/-- **The ends' steps**, for layers on the batch B, whose probes count these caps. -/
structure Ended : Prop where
  marks : Does (markRows.V (M := E.outline) Q) fun X l => N.fit X ∧ Declared H markKeys 0 N.first [] (N.marked X) l
  embeds : ∀ X, N.fit X → Does (embedding E X) fun y l => N.kept y.1 ∧ Declared (fun x => H x ∧ N.marked X x) embedKeys 0 N.embeds []
    (fun x => N.held y.1 x ∧ NamedOn x N.source (Seats.groups B ++ [Readable.bare channels]) (tokens ++ channels) y.2) l
  refused : ∀ t, Coded t tokens → let g := Seats.groups B ++ [Readable.bare channels]
    Tells (fun x => H x ∧ Spread x ⟨.cell, 0, "stream"⟩ g t ∧ Unlit x ⟨.cell, 0, "stream"⟩ g t) (refusals E t) [] N.refusal [] fun _ => True
  probe : ∀ i ≤ layers, ∀ w, ∀ y : Atom.V, ∀ caps before, N.kept w → Bordered y (tokens ++ channels) → (before = none ↔ i = 0) ∧ (∀ t ∈ before, N.sums t) →
    Past y.reads (Menu.probe.V E w.2 i y caps before) fun t l => N.sums t ∧ Declared (fun x => (H x ∧ N.held w x) ∧
      NamedOn x ⟨.cell, i, "stream/x"⟩ (Seats.groups B ++ [Readable.bare channels]) (tokens ++ channels) y ∧
      Tallies B x caps ((capped i).val x.W) ∧ ∀ t ∈ before, N.summed (i - 1) t x) probeKeys i
      (fun x => (N.S.probeRules i).Hold x.W ∧ N.view i x) [] (N.summed i t) l
  heading : ∀ X w, ∀ y : Atom.V, ∀ t, N.fit X → N.kept w → Bordered y (tokens ++ byte :: channels) → N.sums t →
    Does (heading E Q X w.1 (byte :: channels) y t) (fun z => Declared (fun x => (H x ∧ N.marked X x ∧ N.held w x) ∧
      NamedOn x ⟨.cell, layers, "head/input"⟩ (Seats.groups B ++ [Readable.bare (byte :: channels)]) (tokens ++ byte :: channels) y ∧ N.summed layers t x)
      headingKeys 0 N.last [] fun x => N.heads X z x ∧ G (z.reveal E) ∧ (T (z.reveal E) x.θ x.own ↔ N.S.unveilRule.Hold x.W))
  turns : 0 < N.S.turns ∧ E.turns = (range N.S.turns).map (fun j => (N.S.first j, N.few j)) ∧ Bare embeddingLines
  turn : ∀ j < N.S.turns, ∀ X z, ∀ real : Atom.V, N.fit X → MarksRows real embeddingLines (fun _ => true) →
    Does (judge.V (M := E.outline) Q X embeddingLines 32 11 z.next z.chosen z.logit z.allClear real (N.S.first j) (N.few j)) fun y =>
      Declared (fun x => H x ∧ N.heads X z x) turnKeys j (fun x => (turnCore N.S j).Hold x.W) N.S.headTabs fun x =>
        (∀ o ∈ y.2.2, G o) ∧ ((∀ o ∈ y.2.2, T o x.θ x.own) ↔ ∀ z ∈ N.S.telling j, x.Zero z)
  parts : N.S.ticks = 0 ∧ N.S.body.probes = layers + 1 ∧ ∀ x : Both, N.S.rules.Hold x.W ↔ (coreRules N.S).Hold x.W ∧
    (Behind.verdict N.S N.S.flag N.S.excess).Hold x.W ∧ N.S.unveilRule.Hold x.W ∧ ∀ j < N.S.turns, ∀ z ∈ N.S.telling j, x.Zero z
end Readable.Direct
