-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rules of long attention (KL.Far) on committed tables alone, and what a world says of pairs. -/
import Chain.Pairs
import KL.FarFillPairs
noncomputable section
namespace Readable.Chain
open KL KL.Spec KL.Far Finset
open Nemotron (tok each)
open Bf16 (Site Store.level Store.reading exactly)
section
variable (P : Setting) (Z : Bf16.Frame) (B : Seats) (i : ℕ)
def squareOf (s : Site) (floor : ℕ) : Spec.Ex :=
  .sums [Bf16.pair, Bf16.side] ((First.scale floor).ex (Far.codes i s) 0 * First.top.ex (Far.codes i s) 0)
def limits : List Spec.Ex := let r := Far.rows Z B i; let k := reaches Z B i; let R := (bounding P Z B i).zero
  R.take 1 ++ (if P.total then [] else [squareOf i (queries Z B i) 12 - r.number 21 45,
    squareOf i (keys Z B i) 18 + k.number 42 34 - k.number 8 34] ++ R.extract 5 8) ++ (sameCopies Z B i).plain.zero
/-- **The constraints that read held tables alone.** -/
def heldRules : Rules := let R := bounding P Z B i
  .all [P.code.laid (Far.codes i (queries Z B i)), P.code.laid (Far.codes i (keys Z B i)),
    { R with zero := R.zero.extract 1 3 ++ limits P Z B i }]
def tying (s : Site) (least : ℤ) (lift : Spec.Ex) : List Spec.Ex := let f (x : Lin) := x.ex (Far.codes i s) 0
  let both := f P.code.mantissa * f P.code.raised; let size := s.form Store.reading.size; let level := s.form Store.level
  if P.total then [both - 64 * size, f Total.level - level]
  else [both - f First.lacking - size, 4 * level + f First.exponent - 127 + .num least + lift]
def tieRules : Rules := ⟨tying P i (queries Z B i) 14 (.sum Z.source (picked Z B i * Far.lift Z B i)) ++
  tying P i (keys Z B i) 28 (-Far.lift Z B i), [], []⟩
/-- The rules that read what no table holds. -/
def pairRules : List Both := ((earlyRules P Z B i 0).drop 5) ++ [sameCopies Z B i, exactly (sums P Z B i)]
/-- Each one-hot is 1 at its label. -/
def Hot (W : World) : Prop := ∀ j < P.pushes, ∀ e, Ok e →
  (ofPush Z B i j "pairs/b").val W e = e (label P j) → (ofPush Z B i j "pairs/H" [.on [label P j]]).val W e = 1
/-- The weights by octave and the values by head are as defined. -/
def Weighted (W : World) : Prop := Rules.Hold { zero := (tabled P Z B i).zero.take 1 } W ∧
    (exactly ((sums P Z B i).take 1)).Hold W
def Codes (W : World) (s : Site) (Q : List ℕ → States) : Prop :=
  ∀ e, Ok e → let x := Q (vals e s.table.ixs); Coded P ((Far.codes i s).bits W e) x.h x.l x.p x.r
end
/-- What no table holds. -/
def Unkept (n : Nm) : Prop :=
  if n.kind = .cell then ["pairs/", "q_codes/", "k_codes/"].any (·.toList <+: n.key.toList) else n.kind = .long ∧
      n.key = "pairs/seen"
variable [M : Far]
abbrev slotted : Seats := ⟨⟨M.cards, M.slots, M.spans, M.packed⟩, parts⟩
local notation "K" => M.setting
local notation "Z" => M.frame
class Seated : Prop where (ok : Setting.ok K Z slotted) (flat : M.packed = false)
def pairAt (i : ℕ) (e : Env) : Pair := let B := slotted
  ⟨i, e (Bf16.Frame.head Z), B.rows * (B.slots * e B.card + e B.slot) + Nemotron.row B.toBatch e,
    B.rows * (B.slots * e (keyCard B) + e (keySlot B)) + keyRow B e⟩
variable (P : Pairs) (W : World) (i : ℕ)
/-- **The pairs of the world's tables.** -/
def Pairs.Of : Prop := let B := slotted; (heldRules K Z B i).Hold W → ∀ e, Ok e → (pairAt i e).Tiled →
  let h := e (Bf16.Frame.head Z); let row := vals e (tok B.toBatch [Bf16.Frame.head Z])
  let heard (f : List ℕ → ℤ) := ∑ g ∈ range (Bf16.Frame.sources Z), onAt W i (e B.card) h g * f (vals e (keyIx B) ++ [g])
  P.gate (pairAt i e) = (liveAt Z W i (e B.card) h * if Same B e then 1 else farAt W i (e B.card) : ℤ) ∧
  ∀ Q R, Codes K i W (queries Z B i) Q → Codes K i W (keys Z B i) R → ∀ j < Setting.pushes K, P.d (pairAt i e) j =
    distanceOf K ((Far.rows Z B i).bits W e) (fun l => heard (coarseOf K Q R row · l)) (heard (fineOf K Q R row)) (truth (Later
        K B e)) j
/-- The value that a head hears of a key, in units of 2 ^ -133. -/
def seenIn (head c key : ℕ) : ℤ := let B := slotted; let card := key / B.rows / B.slots
  ∑ g ∈ range (Bf16.Frame.sources Z), onAt W i card head g *
    W ((values Z B i).name "value") [card, key / B.rows % B.slots, key % B.rows, g, c]
/-- **The implicit sums have their values.** -/
def Pairs.Summed : Prop := let B := slotted; ∀ e, Ok e → let x := pairAt i e; let f k := P.implicit k i x.head x.row
  (Far.total Z B i).ex.val W e = f 0 1 ∧ (isTotal → (revived Z B i).ex.val W e = f 1 1) ∧
  (mix Z B i).ex.val W e = f 0 (seenIn W i x.head (2 * e Bf16.pair + e Bf16.side))
end Readable.Chain
