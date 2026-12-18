-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKitsSealedKeys.lean: statements 4 and 5 for kits whose provider seals the files, then draws its tables and hashes its draws from keys. After KL/FinalSealedRoomsKeys. -/
import KL.FinalKitsSealed
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference
structure Troupe.Light {p} [Big p] {I} (C : Troupe p I) (L : PairLinks) (blank : C.Secrets) (links e : ℕ) : Prop where
  work : ∀ r, 37 * (C.room r).slots + effort ((C.room r).online false) + effort ((C.room r).online true) + C.S.index.counts.sum + 9 ≤ e
  spare : links * L.opens ≤ C.H.spare
  idle : ∀ m, C.Met blank m []
theorem Fleet.asksNamed {p} [Big p] {F : Fleet p} {y} {blank x : F.Secrets} (ready : F.Ready) (framed : F.Framed y) (one : ∀ i, (F.C i).S.Mode) {e a}
    (light : ∀ i, (F.C i).Light (F.L i) (blank i) (F.budget i).links e) (most : 2 ^ 48 + e ≤ a) :
    (((F.named y).sites blank).service x).AsksAtMost (F.m * a) a 0 :=
  Kits.Sites.service_asks fun i => let ⟨r, q, u⟩ := (ready.named framed).steady i; ⟨_, _, _, _, _, r.1.nodeGood (trees := 2 ^ 26) (V := fun _ => False) (admits := fun _ _ => False) r.2 q
    (by rintro z m l (⟨⟨⟩, -⟩ | ⟨rfl, rfl⟩); exact (congrFun₃ (Troupe.same_named (y i)).1 ..).mpr ((light i).3 m)) (by norm_num) (one i) (fun r => by erw [(same_named (y := y) i).2.2, (same_named (y := y) i).2.2]; exact (light i).1 r) most u ⟨le_rfl, le_rfl⟩ (light i).2⟩
end KL
