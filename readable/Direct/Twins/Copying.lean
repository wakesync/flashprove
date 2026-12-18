-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the steps that copy terms and atoms. -/
import Direct.Tensor
import Protocol.Copies
noncomputable section
namespace Readable.Direct
variable [Setting] {ω : World}
twin Grid.parted Grid.shared Grid.drawn copiedAxes linked copyTerm copyLevel copyRules
abbrev CopyingV := StateT (List ((Atom.V × Axes) × Atom.V)) V
def _root_.Readable.copyAtom.V (link : Atom.V) (t source : Grid.V) (inClass : Bool) : ℕ → Axes → Atom.V → CopyingV Atom.V
  | 0 => fun _ _ _ => V.fail
  | fuel + 1 => copyLevel.V link t source inClass (V link t source inClass fuel)
@[den] theorem den_copyAtom {a b t u s r c n} (ha : den ω a b) (ht : den ω t u) (hs : den ω s r) :
    den ω (copyAtom a t s c n) (copyAtom.V b u r c n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run => nomatch run
  | succ n ih => rw [copyAtom, copyAtom.V]; exact den_app (den_app (den_app (den_app (den_app copyLevel.den ha) ht) hs) rfl) ih
end Readable.Direct
