-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysFixWords.lean: a text fixes no part of the weights (Fixes is empty, Follows and Tight are True); public values stand in the line-up (KL/PinRules, KL/Narrow). -/
import KL.CardsSays
namespace KL.Says.Fix
open Spec Nemotron Bf16 Bridge
open StatementLanguage (Architecture)
structure Fixes where
namespace Fixes
variable (F : Fixes) (X : Whole)
def idle (_ : Fixes) : Bool := true
def plain (_ : Fixes) (a : Architecture) : Architecture := a
def Follows (_ : Fixes) (_ : Architecture) (_ : Numbers) : Prop := True
def Tight (_ : Fixes) (_ : Tensors) : Prop := True
def Passes (_ : Fixes) (X : Whole) (w : Tensors) : Prop := X.once.Passes X.onceData w
def under (b : Branch) : Branch := { b with Format w := b.Format w ∧ F.Tight w }
def onto (b : Late) : Late := { b with Format w := b.Format w ∧ F.Tight w ∧ F.Passes X w }
/-- Untrusted. -/
def naming (N : Naming) : Naming := { N with axes := [1, 2].map (fun n => (Axis.limb n, s!"limb{n}")) ++ N.axes }
variable {F X}
theorem unfixed (_ : F.idle) (a) : F.plain a = a := rfl
theorem owes {p Q Z slots n} {b : Late} {M : Modes p} {E : M.Mode → Data} (e : b.once = X.once ∧ b.onceData = X.onceData) (h : OwesIf (fun W => ∀ q ∈ b.sets, q.Holds W.weights) Q b.toBranch M E Z slots n) :
    OwesIf (fun W => ∀ q ∈ (F.onto X b).sets, q.Holds W.weights) Q (F.onto X b).toBranch M E Z slots n :=
  ⟨fun W D R S => ⟨h.format W D R S, trivial, W, e.2 ▸ D, rfl, e.1 ▸ R⟩, fun L t m => (h.one L t m).mono fun _ => And.left,
    fun _ _ _ _ _ a b c d e => h.claim _ _ _ _ _ a b c d e.1, fun _ _ _ _ _ _ _ a b c d e f g i j => h.right _ _ _ _ _ _ _ a b c d e f g i j.1⟩
theorem owed {p b Z slots n} {M : Modes p} {E : M.Mode → Data} (h : Owes b M E Z slots n) : Owes (F.under b) M E Z slots n :=
  ⟨fun W D R => ⟨h.format W D R, trivial⟩, fun L t m => (h.one L t m).mono fun _ => And.left,
    fun _ _ _ _ _ a b c d e => h.claim _ _ _ _ _ a b c d e.1, fun _ _ _ _ _ _ _ a b c d e f g i j => h.right _ _ _ _ _ _ _ a b c d e f g i j.1⟩
theorem fulfils {p b H Z slots n} {M : Modes p} {E places said} (h : Fulfils (b, H) M E places said Z slots n) : Fulfils (F.under b, { H with Valid w := H.Valid w ∧ F.Tight w }) M E places said Z slots n :=
  ⟨fun w v => h.once w v.1, fun m w g t v => h.batch m w g t v.1, h.verdict⟩
end Fixes
end KL.Says.Fix
