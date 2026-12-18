-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CondKit.lean: what the plain conditions on tensors share. From an earlier text of ../lean-spec. -/
import KL.Ints
import KL.Cells
import KL.Ten
noncomputable section
open Finset
open scoped Classical
namespace Conditions
abbrev Tensors := KL.Spec.Tensors
def rounded (x : ℤ) (k : ℕ) : ℤ := (x + 2 ^ (k - 1)) / 2 ^ k
def bitOf (x : ℤ) (i : ℕ) : ℤ := x / 2 ^ i % 2
def onBits (factors : List ℤ) (x : ℤ) : ℤ :=
  (factors.mapIdx fun i a => a * bitOf x i).sum
def cellsValue (C : KL.Ints.Cells) (x : ℤ) : ℤ :=
  let unit := C.units[((x - 1) / 2 ^ C.cell).toNat]?
  let code : ℤ := unit.elim 0 (·.1)
  let place : ℤ := unit.elim (x - 1 - 2 ^ C.cell * C.units.length)
    fun u => (x - 1) % 2 ^ C.cell + 2 ^ C.cell * u.2
  let z := place / 2 ^ (C.cell - 6)
  let upper : List ℤ := (List.range C.lengths.length).map (bitOf code) ++
    (if x = 0 then 1 else 0) ::
      C.gates.map fun g => (g.1 + onBits g.2 z) / 2
  onBits C.coarse code * (C.one + onBits C.low z +
    (List.zipWith (· * ·) C.high upper).sum)
def takeSteps : (stages : List (ℕ × ℕ)) → ℤ → List ℤ × ℤ
  | [], z => ([], z)
  | (n, s) :: stages, z =>
    let taken := min (z / 2 ^ s) (2 ^ n - 1)
    let (bits, left) := takeSteps stages (z - 2 ^ s * taken)
    ((List.range n).map (bitOf taken) ++ bits, left)
structure Coding where
  (bits columns : ℕ)
def live (mask : List ℕ → ℤ) (n : ℕ) : ℕ :=
  Nat.count (mask [·] = 1) n
def extraBits (long : Bool) : ℕ := if long then 3 else 0
def hiddenPositions (long : Bool) : ℕ := 1024 * 2 ^ extraBits long
def ownGroups (first second : List ℕ → ℤ) : Finset ℕ :=
  (Finset.range 256).filter fun g =>
    g / 64 < live first 4 ∧ g % 64 < live second 64
def activationPart (c : ℕ → ℤ) (x : ℤ) : ℤ :=
  let (steps, left) := takeSteps [(3, 15), (1, 16), (1, 16), (1, 16),
    (1, 17), (1, 17), (1, 18), (1, 18), (1, 18), (1, 18), (1, 19),
    (1, 19)] (if x < 0 then -1 - x else x)
  let bits := (List.range 27).map (bitOf left) ++ 0 :: steps
  c 0 + ∑ i ∈ Finset.range 42,
    c (i + 1) * if x < 0 then 1 - bits.getD i 0 else bits.getD i 0
def codingOf : KL.Ten.Coding → Coding
  | .fine | .finest => ⟨11, 5120⟩ | .two => ⟨10, 5120⟩ | .three => ⟨9, 2560⟩ | .split => ⟨14, 5120⟩
def Everywhere (sizes : List ℕ) (P : List ℕ → Prop) : Prop :=
  ∀ l, List.Forall₂ (· < ·) l sizes → P l
def HasBits (b : ℕ) (sizes : List ℕ) (w : List ℕ → ℤ) : Prop :=
  Everywhere sizes fun l => -2 ^ (b - 1) ≤ w l ∧ w l < 2 ^ (b - 1)
def gaugeOf : KL.Ten.Coding → List (List ℤ) × ℤ
  | .two => ([[97, -124], [64, 256]], 100)
  | .three => ([[16, -104, 32], [80, -8, -96], [128, 192, 256]], 49)
  | .fine => ([[96, 128], [320, -256]], 225)
  | .finest => ([[96, 96, 112], [64, -64, 0], [128, 128, -192]], 9770)
  | .split => ([[1, 0], [0, 1]], 2 ^ 41)
def innerOver (K : KL.Ten.Coding) (n : ℕ) (w : List ℕ → ℤ)
    (u v : List ℕ) : ℤ :=
  let G := (gaugeOf K).1
  let gauged (l : List ℕ) (a c : ℕ) : ℤ :=
    ∑ j ∈ range G.length, (G.getD a []).getD j 0 * w (l ++ [j, c])
  ∑ a ∈ range G.length, ∑ c ∈ range n, gauged u a c * gauged v a c
end Conditions
