-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a key owes behind the doors of the bridge, by the kind of its batch. -/
import Direct.BatchDoorKey
noncomputable section
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge KL.Klv KL.Says KL.Says.Further
variable (K : Key) (N : Labels) (L : Setup) (J : Job) (P : PairPlans)
/-- Numbers and layout. -/
structure Orderly : Prop where
  (snug : Snug (K.slim N) L) (told : K.terms.keys[(K.slim N).own.idxOf K.batch.told]? = some "verdict") (apart : (roll :: (K.slim N).pair.begin.ids).Nodup)
  (once : ∀ g, ((K.side g).commit.data.map (·.1)).Nodup ∧ (K.side g).commit.lists = []) (unfed : ∀ q ∈ K.safeguard.commit.data, q.1 ∉ K.batch.drawn.map (·.1))
/-- Data, own arrays and promises. -/
def Kept : Prop := let U := (K.slim N).unfed; (∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside K.terms U.part.own (J.b.rules ++ J.H.promised) ∧
  P.promised = [(J.vow U L).add (Job.mine U)] ∧ P.promisedOnce = [] ∧ P.guard.promisedOnce = []
variable {K N L J P} {S : Ends.Model} {Y : Honesty} {X : Further} {H : Hiding} {A : Asides} {certs far granted} (o : Orderly K N L)
include o
theorem Orderly.placed (l : J.Lists K N) : J.Placed (K.papers N H A).unfed L := let a := l.placed o.snug o.told o.apart
  ⟨a.lies, a.told, a.base, ⟨a.apart.1, a.apart.2, a.apart.3⟩, a.hid⟩
theorem Orderly.debts {M} (l : J.Lists K N) (f : J.Means (K.papers N H A).unfed L M) (blind : Blind (K.slim N) M) :
    Debts (J.system (K.thin N (J.asides K N L M certs far granted)).unfed M) := let a := l.placed o.snug o.told o.apart
  Job.debts ⟨a.lies, a.told, a.base, ⟨a.apart.1, a.apart.2, a.apart.3⟩, a.hid⟩ ⟨f.1, f.2, f.3, f.4, f.5, f.6⟩ l blind o.once o.unfed
variable (k : Single L S Y)
include k
theorem flat_doors : let U := (K.slim N).unfed; let J := flatJob U L S Y; let A := J.asides K N L (pairMeaning U L) certs far granted; let T := (K.papers N H A).unfed
    K.batch.lists = [] → flatSizes T L = [] → Bridge.FlatDebts (K.thin N A).unfed L ∧ (Roomy T L (unshared T L) → Kept K N L J P → Bridge.FlatTotal T L P) :=
  fun e c => have l := flat_lists o.apart.of_cons e
  ⟨o.debts l (k.flat_means c) o.snug.blind, fun r x => k.flat_total (o.placed l) c r (Job.backed H o.snug.blind x.1 x.2.1 x.2.2)⟩
theorem packed_doors : let U := (K.slim N).unfed; let J := packedJob U S Y; let A := J.asides K N L (pairMeaning U L) certs far granted; let T := (K.papers N H A).unfed
    K.terms.prompted = none → packedSizes T L = [] → PackedDebts (K.thin N A).unfed L ∧ (Roomy T L (packedBatch T) → Kept K N L J P → PackedTotal T L P) :=
  fun e c => have l := packed_lists o.apart.of_cons e
  ⟨o.debts l (k.packed_means c) o.snug.blind, fun r x => k.packed_total (o.placed l) c r (Job.backed H o.snug.blind x.1 x.2.1 x.2.2)⟩
variable (top : K.verdicts ≤ 2 ^ 120 ∧ X.top + 1 = K.terms.bits + K.terms.prompted.isSome.toNat)
include top
theorem told_flat_doors : let U := (K.slim N).unfed; let D := S.at (unshared U L) K.terms.toManner; let I := flatJob U L S Y; let J := I.told U X D
    let A := J.asides K N L (X.meaning U L) certs far granted; let T := (K.papers N H A).unfed
    K.batch.lists = [] → K.terms.prompted = none → flatSizes (full T) L = [] → X.toTelling.ok D I.b →
    X.FlatDebts (K.thin N A).unfed L ∧ (Roomy T L (unshared T L) → Spare U X I D → Kept K N L J P → X.FlatTotal T L P) := by
  intro U D I J A T e pn c ok
  have l : J.Lists K N := let l := flat_lists (L := L) (S := S) (Y := Y) o.apart.of_cons e; ⟨l.1, l.2, l.3⟩; have h := k.told_flat (T := T) (P := P) top c pn ok
  exact ⟨o.debts l h.1 o.snug.blind_told, fun r s x => h.2 (o.placed l) r s (Job.backed H o.snug.blind_told x.1 x.2.1 x.2.2)⟩
theorem told_packed_doors : let U := (K.slim N).unfed; let D := S.at (packedBatch U) K.terms.toManner; let I := packedJob U S Y; let J := I.told U X D
    let A := J.asides K N L (X.meaning U L) certs far granted; let T := (K.papers N H A).unfed
    K.terms.prompted = none → packedSizes (full T) L = [] → X.toTelling.ok D I.b →
    X.SharedDebts (K.thin N A).unfed L ∧ (Roomy T L (packedBatch T) → Spare U X I D → Kept K N L J P → X.SharedTotal T L P) := by
  intro U D I J A T pn c ok
  have l : J.Lists K N := let l := packed_lists (S := S) (Y := Y) o.apart.of_cons pn; ⟨l.1, l.2, l.3⟩; have h := k.told_packed (T := T) (P := P) top c pn ok
  exact ⟨o.debts l h.1 o.snug.blind_told, fun r s x => h.2 (o.placed l) r s (Job.backed H o.snug.blind_told x.1 x.2.1 x.2.2)⟩
theorem behind_doors {n} : let U := (K.slim N).unfed; let D := S.at (unshared U L) K.terms.toManner; let I := behindJob U L S Y n; let J := I.told U X D
    let A := J.asides K N L (X.meaning U L) certs far granted; let T := (K.papers N H A).unfed
    K.batch.lists = [] → (∀ q ∈ K.batch.data, q.1 ≠ 2 ^ 40) → Classes T L S n → X.toTelling.ok D I.b →
    X.SharedDebts (K.thin N A).unfed L ∧ (Roomy T L (unshared T L) → Spare U X I D → Eased U L S Y n → Kept K N L J P → X.SharedTotal T L P) := by
  intro U D I J A T e far c ok
  have l : J.Lists K N := let l := behind_lists (L := L) (S := S) (Y := Y) (n := n) o.apart.of_cons e (Option.isSome_of_mem c.prompted) far; ⟨l.1, l.2, l.3⟩
  have h := k.told_behind (P := P) top c ok
  exact ⟨o.debts l h.1 o.snug.blind_told, fun r s z x => h.2 (o.placed l) r s z (Job.backed H o.snug.blind_told x.1 x.2.1 x.2.2)⟩
end Readable.Roll
