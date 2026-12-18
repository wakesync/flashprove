-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of the descent. -/
import Direct.Twins.DescentTypes
noncomputable section
namespace Readable.Direct
variable [Setting] {ω : World}
/-- The unknown operands of a summand, by number. -/
abbrev Operands := ℕ → Tabs F → Values
/-- The prover computes operands from its tables and weights. -/
def V.operands (y : ℕ → Operands) : V Unit := V.ghost fun m => m.operands fun n i h => y n i (m.get "table" · h)
def _root_.Readable.Move.V.operands (m : Move.V) : Operands := fun j θ is =>
  (m.masked[j]!).1.val θ m.masked[j]!.2 (assign 0 (m.masked[j]!.2.zip is))
/-- The entry whose indices on these groups of axes spell these numbers, or 0. -/
def spelled (f : (Axis → ℕ) → F) (groups : List Axes) (l : List ℕ) : F :=
  sumOn groups.flatten (fun η => if groups.map (fun A => flat.V A (A.map η)) = l then f η else 0) 0
/-- A whole tensor on (card, run, row, column). -/
def wholeEntries (x : (Atom.V × ℕ) × Axes × (Axes × Axes) × Bool) (θ : Tabs F) (l : List ℕ) : F :=
  spelled (fun η => x.1.1.val θ (x.1.1.axes.map η)) [x.1.1.axes.take 1, Readable.bare x.2.1, Readable.bare x.2.2.1.1, Readable.bare x.2.2.1.2]
    (if x.2.2.2 then [l[0]!, 1024 * l[1]! + l[2]!, 0, l[3]!] else l)
@[den] theorem den_moves {a : List Move} {b} : den ω a b →
    den ω (hint "moves" a) (V.operands fun n => b[n]?.elim 0 (·.operands)) := fun _ => den_hint
@[den] theorem den_wholes {a : List ((Atom × ℕ) × Axes × (Axes × Axes) × Bool)} {b} : den ω a b →
    den ω (hint "wholes" a) (V.operands fun _ i => b[i]?.elim 0 wholeEntries) := fun _ => den_hint
/-- The tensor plus its masks, on (card, index on the other axes). -/
def V.telling (a : Tensor.V) (axes : Axes) (masks : SecretV) : V Unit := V.ghost fun m => m.say fun h =>
  spelled (fun η => a.val (m.get "table" · h) η + m.of masks h (axes.map η)) [axes.take 1, axes.tail]
@[den] theorem den_told {a : Tensor × Axes × Secret} {b} : den ω a b →
    den ω (hint "told" a) (V.telling b.1 b.2.1 b.2.2) := fun _ => den_hint
end Readable.Direct
