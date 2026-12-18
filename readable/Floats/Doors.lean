-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a key of the function in bf16 owes behind the doors of the bridge, by the kind of its batch. -/
import Direct.BatchDoors
import Floats.DoorKinds
noncomputable section
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge KL.Klv KL.Says KL.Says.Further
variable {K : Key} {N : Labels} {L : Setup} {W : Bf16.Whole} {X : Further} {H : Hiding} {certs far granted}
variable (o : Orderly K N L)
include o
/-- Lists don't depend on the function. -/
def nobody : Honesty := ⟨⟨⊥, [], [], fun _ => {}, 0⟩, 0, []⟩
theorem flatLate_lists (e : K.batch.lists = []) : (flatLate (K.slim N).unfed W).Lists K N :=
  let l := flat_lists (L := L) (S := W.ends) (Y := nobody) o.apart.of_cons e; ⟨l.1, l.2, l.3⟩
theorem packedLate_lists (e : K.terms.prompted = none) : (packedLate (K.slim N).unfed W).Lists K N :=
  let l := packed_lists (S := W.ends) (Y := nobody) o.apart.of_cons e; ⟨l.1, l.2, l.3⟩
theorem behindLate_lists {n} (e : K.batch.lists = []) (p : K.terms.prompted.isSome) (far : ∀ q ∈ K.batch.data, q.1 ≠ 2 ^ 40) :
    (behindLate (K.slim N).unfed W n).Lists K N :=
  let l := behind_lists (L := L) (S := W.ends) (Y := nobody) (n := n) o.apart.of_cons e p far; ⟨l.1, l.2, l.3⟩
theorem flatLate_doors : let U := (K.slim N).unfed; let J := flatLate U W
    let A := J.asides K N L (pairMeaning U L) certs far granted
    let T := (K.papers N H A).unfed; Lone T L W (unshared T L) → K.batch.lists = [] → flatSizes T L = [] →
    Bridge.FlatDebts (K.thin N A).unfed L ∧ ∀ P, (L.lineup.served → Kept K N L J P → Bridge.FlatTotal T L P) :=
  fun k e c => have l := flatLate_lists o e
  ⟨o.debts l (k.flat_means c) o.snug.blind, fun _ r x => k.flat_total c r (o.placed l)
    (Job.backed H o.snug.blind x.1 x.2.1 x.2.2)⟩
theorem packedLate_doors : let U := (K.slim N).unfed; let J := packedLate U W
    let A := J.asides K N L (pairMeaning U L) certs far granted
    let T := (K.papers N H A).unfed; Lone T L W (packedBatch T) → K.terms.prompted = none → packedSizes T L = [] →
    PackedDebts (K.thin N A).unfed L ∧ ∀ P, (L.lineup.served → Kept K N L J P → PackedTotal T L P) :=
  fun k e c => have l := packedLate_lists o e
  ⟨o.debts l (k.packed_means c) o.snug.blind, fun _ r x => k.packed_total c r (o.placed l)
    (Job.backed H o.snug.blind x.1 x.2.1 x.2.2)⟩
variable (top : K.verdicts ≤ 2 ^ 120 ∧ X.top + 1 = K.terms.bits + K.terms.prompted.isSome.toNat)
include top
theorem told_flatLate_doors : let U := (K.slim N).unfed; let D := W.ends; let I := flatLate U W; let J := I.told U X D
    let A := J.asides K N L (X.meaning U L) certs far granted; let T := (K.papers N H A).unfed
    Lone T L W (unshared T L) → K.batch.lists = [] → K.terms.prompted = none → flatSizes (full T) L = [] → X.toTelling.ok D I.b →
    X.FlatDebts (K.thin N A).unfed L ∧ ∀ P, (L.lineup.served → Spare U X I D ∧ Spared X D W.late W.more → Kept K N L J P →
      X.FlatTotal T L P) := by
  intro U D I J A T k e pn c ok
  have l : J.Lists K N := let l := flatLate_lists (W := W) o e; ⟨l.1, l.2, l.3⟩; have h := k.told_flat top c pn ok
  exact ⟨o.debts l h.1 o.snug.blind_told, fun _ r s x => h.2 _ (o.placed l) r s (Job.backed H o.snug.blind_told x.1 x.2.1 x.2.2)⟩
theorem told_packedLate_doors : let U := (K.slim N).unfed; let D := W.ends; let I := packedLate U W; let J := I.told U X D
    let A := J.asides K N L (X.meaning U L) certs far granted; let T := (K.papers N H A).unfed
    Lone T L W (packedBatch T) → K.terms.prompted = none → packedSizes (full T) L = [] → X.toTelling.ok D I.b →
    X.SharedDebts (K.thin N A).unfed L ∧ ∀ P, (L.lineup.served → Spare U X I D ∧ Spared X D W.late W.more → Kept K N L J P →
      X.SharedTotal T L P) := by
  intro U D I J A T k pn c ok
  have l : J.Lists K N := let l := packedLate_lists (W := W) o pn; ⟨l.1, l.2, l.3⟩; have h := k.told_packed top c pn ok
  exact ⟨o.debts l h.1 o.snug.blind_told, fun _ r s x => h.2 _ (o.placed l) r s (Job.backed H o.snug.blind_told x.1 x.2.1 x.2.2)⟩
theorem behindLate_doors {n} : let U := (K.slim N).unfed; let D := W.ends; let I := behindLate U W n; let J := I.told U X D
    let A := J.asides K N L (X.meaning U L) certs far granted; let T := (K.papers N H A).unfed
    Lone T L W (unshared T L) → K.batch.lists = [] → (∀ q ∈ K.batch.data, q.1 ≠ 2 ^ 40) → Judges T L W n → X.toTelling.ok D I.b →
    X.SharedDebts (K.thin N A).unfed L ∧
      ∀ P, (L.lineup.served → Spare U X I D ∧ Spared X D W.late W.more → Relaxed U L W n → Kept K N L J P →
        X.SharedTotal T L P) := by
  intro U D I J A T k e far c ok
  have l : J.Lists K N := let l := behindLate_lists (W := W) (n := n) o e (Option.isSome_of_mem c.prompted) far; ⟨l.1, l.2, l.3⟩
  have h := k.told_behind top c ok
  exact ⟨o.debts l h.1 o.snug.blind_told, fun _ r s z x => h.2 _ (o.placed l) r s z (Job.backed H o.snug.blind_told x.1 x.2.1
    x.2.2)⟩
end Readable.Roll
