-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a family of a class owes the schedule (KL.Menu.Family). -/
import Direct.Masked
import Direct.Timetable
import Direct.Twins.MenuKinds
import KL.MenuBody
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model
variable [Setting] [Booked] [M : Outline] (B : Batch) [Seats B]
abbrev onChannels : Dict := (KL.Menu.channel, Readable.bare channels) :: Seats.dict B
/-- A count by token. -/
def Tallies (x : Both) (a : Tensor.V) (f : Env → ℤ) : Prop := Eqs .everywhere x (Seats.dict B) a f ∧ a.axes ⊆ tokens ∧ Unnumbered a
/-- The table of codes on these tokens. -/
structure Coded (t : Grid.V) (T : Axes) : Prop extends FieldsOn t [("code", 14)] true where
  sized : Grid.sized.V t = T ++ channels
/-- What all families read of stream i. -/
structure _root_.Readable.Menu.Stream.V.Core (s : Menu.Stream.V) (i : ℕ) (x : Both) : Prop where
  code : let g := Seats.groups B ++ [Readable.bare channels]; Spread x ⟨.cell, i, "stream"⟩ g s.table ∧ Unlit x ⟨.cell, i, "stream"⟩ g s.table
  value : NamedOn x ⟨.cell, i, "stream/x"⟩ (Seats.groups B ++ [Readable.bare channels]) (tokens ++ channels) s.x
  features : NamedOn x ⟨.cell, i, "stream/features"⟩ (Seats.groups B ++ [[three], Readable.bare channels]) (tokens ++ three :: channels) s.features
/-- What family k keeps in the stream. -/
def _root_.Readable.Menu.Stream.V.part (s : Menu.Stream.V) : ℕ → Atom.V ⊕ Tensor.V | 0 => .inl s.ints | 1 => .inr s.step | _ => .inl s.wide
def _root_.Readable.Menu.Stream.V.But (s s' : Menu.Stream.V) (k : ℕ) : Prop :=
  (s'.table = s.table ∧ s'.x = s.x ∧ s'.features = s.features) ∧ ∀ j < 3, j ≠ k → s'.part j = s.part j
/-- The caps have grown by these. -/
def Capped (s s' : Menu.Stream.V) (now later : Spec.Ex) (x : Both) : Prop := ∀ f,
  (Tallies B x s.caps f → Tallies B x s'.caps fun e => f e + now.val x.W e) ∧
  (Tallies B x s.capsLater f → Tallies B x s'.capsLater fun e => f e + later.val x.W e)
/-- What the text shows of a family: by layer, its names, rules, tabs and caps, and what it keeps. -/
structure Shown' where
  (names : ℕ → List Nm) (rules : ℕ → Known) (tabs : ℕ → List Tab) (now later : ℕ → Spec.Ex) (own : ℕ → Atom.V ⊕ Tensor.V → Known)
/-- m writes family k's part of stream i, given H. -/
def Writes (S : Shown') (k i : ℕ) (H : Known) (into : Menu.Stream.V) (m : RV Menu.Stream.V) : Prop :=
  Does m fun s l => ((∀ v ∈ l, v.Inside) ∧ into.But s k) ∧ Tells (fun x => H x ∧ into.Core B i x) l (S.names i) (S.rules i) (S.tabs i)
    fun x => S.own i (s.part k) x ∧ Capped B into s (S.now i) (S.later i) x
/-- **Start and blocks.** -/
structure Blocks (F : Menu.Family.V) (S : Shown') (k : ℕ) (H : Known) (source : Nm) : Prop where
  start : ∀ y into, Coded into.table tokens → (k = 1 → into.step = 0) →
    Writes B S k 0 (fun x => H x ∧ NamedOn x source (Seats.groups B ++ [Readable.bare channels]) (tokens ++ channels) y) into (F.start y into)
  block : ∀ i < layers, ∀ old into, Coded old.table tokens → Coded into.table tokens → (k = 1 → into.step = 0) →
    Writes B S k (i + 1) (fun x => H x ∧ old.Core B i x ∧ S.own i (old.part k) x) into (F.block i old into)
variable [KL.Menu.Depth]
/-- **These are the rules of G.** Tables are 0 where they are dead, which G only promises of hashed ones. -/
structure Shown'.Are (S : Shown') (G : KL.Menu.Family) (H : Known) : Prop where
  names : ∀ i ≤ layers, (S.names i).Nodup ∧ ∀ n ∈ S.names i, n.kind = .cell ∧ n.layer % 128 = i ∧ n.key ∈ G.keys
  sound : ∀ i ≤ layers, ∀ x, H x → S.rules i x → (G.rules B i).Hold x.W
  honest : ∀ i ≤ layers, ∀ x, H x → (G.rules B i).Hold x.W → (G.promised B i).Hold x.W → S.rules i x
  tabs : ∀ i ≤ layers, S.tabs i ⊆ G.tabs B i
  caps : ∀ i ≤ layers, S.now i = G.nowEx B i ∧ S.later i = G.laterEx B i
/-- **The forms** of the code, on the live channels and bytes. -/
structure Forms (F : Menu.Family.V) (G : KL.Menu.Family) (H : Known) (byte : Axis) : Prop where
  owner : ∀ x, H x → Eqs .everywhere x (Seats.dict B) (Menu.View.on.V F.owner) ((G.switch 0 "family").val x.W)
  forms : ∀ t, Coded t tokens → Does (F.forms (Grid.field.V t "code")) fun y l => (l = [] ∧ y.1.axes ≠ [] ∧ y.2.axes ≠ []) ∧ ∀ i x, H x →
    let Z := Zone.of True channels; SitsOn Z x (onChannels B) t (KL.Menu.stream B i) → Eqs Z x (onChannels B) y.1 ((G.x.on (KL.Menu.stream B i)).val x.W) ∧
      Eqs Z x ((Ints.three, [three]) :: onChannels B) y.2 ((KL.Menu.featuresOn B i G).val x.W)
  head : ∀ t, Coded t tokens → Does (F.headForm (Grid.field.V t "code") byte) fun y l => (l = [] ∧ y.axes ≠ []) ∧ ∀ x, H x →
    let Z := Zone.of True (byte :: channels); SitsOn Z x (onChannels B) t (KL.Menu.stream B KL.Menu.layers) →
      Eqs Z x ((KL.Menu.byte, Readable.bare [byte]) :: onChannels B) y ((KL.Menu.headOn B G).val x.W)
/-- **Family k of the text is G.** -/
def Plays' (F : Menu.Family.V) (G : KL.Menu.Family) (k : ℕ) (H : Known) (byte : Axis) : Prop :=
  Forms B F G H byte ∧ ∃ S, Blocks B F S k H embedded ∧ S.Are B G H
end Readable.Direct
