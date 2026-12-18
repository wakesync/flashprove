-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopIndexedCounts.lean: our layout is plain, and its hashes are within the counts of statements 4 and 5 under keys. -/
import KL.IopIndexedOurs
import KL.IopIndexedServes
namespace KL.Guarded
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
variable {p : ℕ} [Big p] {S : Guarded p} (F : S.Formed) (front : ℕ) (frame : Bytes) (U : ServiceTypes) (proof : U.Package → ProofFiles)
include F
theorem Formed.plain : (S.indexedLayout front frame).Plain := ⟨fun _ _ _ => rfl, fun _ => ⟨8 * S.indexSizes.2.2, by show 16 * _ = _; omega⟩, rfl⟩
theorem Formed.counts (yes : S.passes) : (S.indexedLayout front frame).Counts U proof (S.calls / 2) S.calls (2 ^ 47) ∧ (Nonempty S.Mode → S.index.pieces.length ≤ S.calls / 2) := by
  have k m := (S.tagged front).spun_sized U proof m yes
  refine ⟨⟨fun _ => ⟨⟨Nat.clog_le_of_le_pow F.positive.2.1, nofun⟩, F.positive.2.1, rfl⟩, fun _ _ _ _ h => (ruleOf_parts h).2, fun m a s o x y => ?_, fun m => ?_, fun m _ _ _ => ?_⟩, fun ⟨m⟩ => ?_⟩
  · obtain ⟨v, e, c, -⟩ := (F.calm (List.replicate 64 0 ++ a) (Iop.isSecond o) (((S.tagged front).at s).seenBoth m x.1 y.1)).2
    rw [roundsFrom_eq, List.drop_left' List.length_replicate] at e
    exact (congrArg (Spends · _) ((IndexedIop.Proof.undress_dress ..).symm.trans ((congrArg IndexedIop.Proof.undress e).trans (IndexedIop.Proof.undress_dress ..)))).mpr c.spends
  · obtain ⟨n, l, a, -, c⟩ := k m; change _ ≤ S.calls at c
    obtain ⟨x, y, z, u, v, w, le⟩ := light_of a (small_salted (S.model.sizes (sides yes).1 true).1) (by rintro _ ⟨⟩; exact small_salted (S.safe.sizes (sides yes).2 true).1)
    exact ⟨x, y, z, u, v, w, le.trans (by omega)⟩
  · obtain ⟨n, l, a, b, c⟩ := k m; change _ ≤ S.calls at c; exact few_le (a.resolve b ..) (by omega)
  · obtain ⟨n, l, ⟨_, _, _, _, _, -, -, -, -, le⟩, -, c⟩ := k (m, ⟨List.replicate 64 0, List.length_replicate⟩); change _ ≤ S.calls at c
    replace le : S.index.pieces.length ≤ n := le_trans (by show _ ≤ 32 + S.index.pieces.length + _ + _ + _ + _ + _ + _; omega) le
    omega
end KL.Guarded
