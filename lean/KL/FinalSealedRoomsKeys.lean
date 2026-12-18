-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSealedRoomsKeys.lean: statements 4 and 5 over rooms for a provider that seals its files, then draws its tables and hashes its draws from keys. -/
import KL.FinalSealedRooms
import KL.FinalRoomsRide
noncomputable section
namespace KL
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
theorem Troupe.asksNamed {I p} [Big p] {C : Troupe p I} {J trees budget e} (x) {first blank V y} (one : C.S.Mode) (a : C.S.passes) (b : (Spun.atLink C.S).passes) (each : ∀ i, (C.room i).passes)
    (work : ∀ i, 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ e) :
    ((((C.named x).dressed first blank V trees).linkingService ((C.named x).later J first blank V trees) y).within budget).AsksAtMost C.S.toPair.sizes.start (C.S.toPair.sizes.start + e + (Spun.atLink C.S).toPair.sizes.start) 0 := by
  have u i : ((C.named x).room i).passes := by rw [room_named]; exact Pair.passes_named (S := (C.room i).toPair) x.bound x.guardBound (each i)
  have a : (C.named x).S.passes := Pair.passes_named (S := C.S.toPair) x.bound x.guardBound a
  have b : (Spun.atLink (C.named x).S).passes := Pair.passes_named (S := (Spun.atLink C.S).toPair) x.bound x.guardBound b
  have k := asksWithLinks (C := C.named x) (L := J) (blank := blank) (V := V) first one trees a u work b y budget
  rwa [show (C.named x).S.toPair.sizes = C.S.toPair.sizes from rfl, show (Spun.atLink (C.named x).S).toPair.sizes = (Spun.atLink C.S).toPair.sizes from rfl] at k
theorem Cards.Rooms.foundUnder {I} {C : Troupe HashCore.F128.p128 I} {J K most first blank budget e} (x) (one : C.S.Mode) (r : C.best.Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180)) (r' : (C.best.atLink J K).Steady (2 ^ 24) most (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180))
    (work : ∀ i, 37 * (C.best.room i).slots + effort ((C.best.room i).online false) + effort ((C.best.room i).online true) + C.best.S.index.counts.sum + 9 ≤ e) (each : ∀ i, (C.best.room i).passes) (turns queries bitChecks y) :
    (HoldsInEveryRun (unruledUnder C J first blank budget x y) (Limits.withLinks ⟨C.Fits y, turns, queries, bitChecks⟩) fun hash view => SearchesFind hash → (C.best.named x).Shows J first blank (fun _ => True) (2 ^ 26) y budget hash view) ∧
    (unruledUnder C J first blank budget x y).AsksAtMost C.S.toPair.sizes.start (C.S.toPair.sizes.start + e + (Spun.atLink C.S).toPair.sizes.start) 0 :=
  have a := r.named (C := C.best) x; have b := r'.namedLink (C := C.best) x
  ⟨Troupe.Steady.servesFound (C := C.best.named x) first blank _ a b y budget ⟨C.Fits y, turns, queries, bitChecks⟩ fun _ _ k => (congrFun₃ (Troupe.same_named (C := C.best) x).1 ..).mpr k.met, Troupe.asksNamed (C := C.best) x one r.one.base.1.passes r'.one.base.1.passes each work⟩
end KL
