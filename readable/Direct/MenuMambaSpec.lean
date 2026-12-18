-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What state space blocks are handed. -/
import Direct.MenuMambaKit
import Direct.MenuMambaWindows
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Readable.Direct.Super
open KL.Super.Hybrid (head Source)
open Nemotron (tok cell)
open Nemotron.Axis (channel)
variable [Setting] [Booked] [M : Outline] [Bd : Hybrid.Bounds] [Super.Hybrid.Shape] [S : Scene] [Classy S.B] [G : Geo] (K : Masks) (Z : Zone) (H : Known)
/-- What lies behind a token. -/
structure Behinds (b : Behind.V) : Prop where
  last : ∀ x, H x → Is x (G.keyed ++ atG []) b.last ((K.sums S.back).val x.W)
  opening : ∀ x, H x → Is x (atG []) b.opening ((K.sums S.opening).val x.W)
  number : Makes b.number fun a => ∀ x, H x → Is x (atG []) a ((K.sums S.numbered).val x.W)
structure Weighted (w : String → Tensor.V) (x : Both) : Prop where
  heads : ∀ key ∈ ["step_scale", "step_bias", "rate", "skip", "floor"], Zoned Z x onHeads (w key) ((K.sums (S.w key [head])).val x.W)
  channels : ∀ key ∈ ["x_bias", "z_scale"], Zoned Z x (onHeads [cD]) (w key) ((K.sums (S.w key [head, channel])).val x.W)
  states : Zoned Z x (atG [sideD, stateD]) (w "bc_bias") ((K.sums (S.w "bc_bias" [Nemotron.Axis.side, Nemotron.Axis.state])).val x.W)
/-- The table of marks. -/
def Marking (m : Menu.View) (i : ℕ) : Prop := ∀ edges H' tabs, K.tab S.marks ∈ tabs →
  (∀ x, H' x → H x ∧ Fitting K Z x ∧ Zoned Z x (onHeads [edgeD]) edges ((K.sums (S.edges i)).val x.W)) → Does (marks.V m edges) fun hots l =>
    (∀ a ∈ hots, Scan.Own a) ∧ Spoken H' l [cell i "mamba/steps/marks"] (Told K S.marks.own {}) tabs (Hots i Z · hots)
variable (w : String → Tensor.V) (U : Sums.V) (old into : Menu.Stream.V) (r : Source) (i : ℕ)
/-- What both kinds share. -/
structure Shared (b : Behind.V) (m : Menu.View) : Prop extends Behinds K H b where
  known : ∀ x, H x → Fitting K Z x ∧ Weighted K Z w x ∧ Zoned Z x (atG [sideD, stateD]) U.bc ((K.sums S.bc).val x.W) ∧ Zoned Z x onHeads U.step ((K.sums S.step).val x.W)
  marks : Marking K Z H m i
/-- A kind of state space block, and what its last steps say. -/
structure Breed where
  (K : Masks) (Z : Zone) (k : Menu.View) (j : ℕ) (names : List Nm) (R : Known) (tabs : List Tab) (step cap : Spec.Ex)
abbrev normedAt (j : ℕ) (k : Menu.View) (y : Atom.V) (x : Both) : Prop :=
  NamedOn x (cell j "mamba/gate/normed") (groupsOf [(head, hA), cD]) (k.tokens ++ (mixerHeads ++ headChannels)) y
/-- What a kind is handed. -/
structure Handed (ε : Spec.Ex) (wide : Bool) (T : Breed) : Prop where
  sub : ∀ D, T.Z.Inside Z D
  known : ∀ x, H x → Fitting T.K T.Z x ∧ Weighted T.K T.Z w x ∧ Super.Reads S.B T.Z old r x ∧ ∀ hots, Hots i T.Z x hots → Windows T.K T.Z x hots
  x : Makes (U.x T.k) fun a => ∀ x, H x → Zoned T.Z x (onHeads [cD]) a ((T.K.sums S.x).val x.W)
  z : Makes (U.z T.k) fun a => ∀ x, H x → Zoned T.Z x (onHeads [cD]) a ((T.K.sums S.z).val x.W)
  least : ε.free = [] ∧ Makes (wordsOf.V "model/super/group_epsilon" [] 33) fun a => ∀ x, H x → Is x [] a ((T.K.sums ε).val x.W)
  close : ∀ o s y H', into.But s 1 → (∀ x, H' x → H x ∧ normedAt T.j T.k y x ∧ Entered S.B T.Z T.k o r x) →
    Ends S.B s H' (StateT.lift (U.leave T.k y) >>= fun u => ended.V T.k w (Super.Mamba.last wide) (if wide then Super.afterWide else Super.afterNarrow) o
      (times.V u (w (Super.Mamba.last wide))) s) T.names T.R T.tabs T.step T.cap
def sharedNames : List Nm := ["bc/table", "bc/silu", "bc/words", "bc/shifted", "steps/state", "steps/gain_words", "steps/step_words", "steps/weight_words",
  "steps/weights", "steps/marks"].map fun k => cell i ("mamba/" ++ k)
def ownNames (j : ℕ) : List Nm := ["x/table", "x/silu", "gate/multipliers", "gate/table", "gate/y", "gate/silu", "gate/sums", "gate/squares", "gate/lengths",
  "gate/length", "gate/root", "gate/factor", "gate/normed"].map fun k => cell j ("mamba/" ++ k)
def sharedRules : Rules := .all ((S.tabs i).map (·.own) ++ S.hashed i)
def ownRules (ε : Spec.Ex) (j : ℕ) (wide : Bool) : Rules := .all ((S.ownTabs i j wide).map (·.own) ++ { zero := [S.squareRule j] } :: S.norm i j wide ε)
def Breed.told (T : Breed) (ε : Spec.Ex) (wide : Bool) : Known := fun x => Told T.K (ownRules i ε T.j wide) (S.ownPromised T.j wide) x ∧ T.R x
def Breed.all (T : Breed) (wide : Bool) : List Tab := (S.ownTabs i T.j wide).map T.K.tab ++ T.tabs
end Readable.Direct.Mamba
