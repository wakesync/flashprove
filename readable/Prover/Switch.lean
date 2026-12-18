-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover at the switch. -/
import Chain.Pieces
import Chain.Blocks
import Prover.BinaryEnd
import Protocol.Chain.Switch
noncomputable section
namespace Readable
open KL Finset Direct Chain
twin_structure WordsG Switched Switch End
variable [Setting] (θ : Tabs Direct.F)
local notation "c" => Setting.parameters.cards
namespace Chain
def WordsG.V.bits (x : WordsG.V) : LeafV := ⟨⟨64 :: x.words.shape, binaryF x.words.entry (tops x.words.shape) 64⟩, none⟩
/-- Bit n of an element. -/
def bitAt (bits : LeafV) (l : List ℕ) (n : ℕ) : Direct.F := bits (n % 64 :: l ++ [n / 64])
def Switched.V.over {R : Type} [CommRing R] (x : Switched.V) (f : List ℕ → R) : R :=
  ∑ card ∈ range c, overAll x.W.words.shape.tail.dropLast (f <| card :: ·)
def elementM (terms : List Switched.V) (n : ℕ) : E :=
  (terms.map fun x => x.over fun l => bitOf (bitAt x.W.bits l n) * x.table.pairE θ l[0]! (x.pair l)).sum
/-- The number of set bits whose weight has bit j. -/
def setBits (all : List ((ℕ → ℕ → Direct.F) × LeafV)) (j : ℕ) : ℕ :=
  (all.map fun q => ∑ n ∈ range 128, ∑ b ∈ range 128, bitOf (bitAt q.2 [n, b] j) * bitOf (q.1 n b)).sum
def Switch.V.count (x : Switch.V) : ℕ → ℕ := setBits (x.groups.map fun y => ((bitsOfE <| elementM θ y.1 ·), y.2.bits))
end Chain
namespace Direct
def Mind.switched (m : Mind) (terms : List Switched.V) : Mind :=
  m.operands fun _ _ h l => (((elementM (m.get "table" · h) terms (128 / c * l[0]! + l[1]!)).co l[2]!).toNat : ℕ)
def Mind.setBits (m : Mind) (q : SecretV × Switch.V) : Mind :=
  m.fill q.1 fun h l => if (q.2.count (m.get "table" · h) (128 / c * l[0]! + l[1]!)).testBit l[2]! then 1 else 0
variable {ω : World}
@[den] theorem den_switched' {a : List Switched} {b} : den ω a b → den ω (hint "switched" a) (V.ghost (·.switched b)) := fun _ => den_hint
@[den] theorem den_setBits {a : Secret × Switch} {b} : den ω a b → den ω (hint "counts" a) (V.ghost (·.setBits b)) := fun _ => den_hint
@[den] theorem den_overAllE {ns f g} : den ω f g → den ω (overAllE ns f) (overAll ns g) := fun h => Reads.overAll h
twin endThird Switched.onWords weighGroup weighGroups switch
end Readable.Direct
