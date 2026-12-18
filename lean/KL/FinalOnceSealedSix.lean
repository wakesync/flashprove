-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSealedSix.lean: statement 6 for files that are first sealed under the hash function of the game, under keys for batches and one-time files; for one setup, and for rooms on one copy and on renewed copies.
 -/
import KL.FinalOnceCopies
import KL.FinalOnceSealed
import KL.FinalOnceAnyMet
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
section
variable {setup : Setup} (provider : Provider setup) (sealer : DeterministicOracleAlgorithm Picked)
abbrev bytesOf : RandomizedOracleAlgorithm Seal := sealer.asExperimentStep.bind fun picked => .done picked.seal
/-- The files are the setup's under other bytes, have the form that keys ask, and pass their tie at every hash function. -/
def Setup.OnceTies (setup : Setup) : Prop := ∀ hash, let picked := sealer.evaluate hash; (picked.setup = setup ∧ picked.files.FormedOnce) ∧ (Once.tie picked).evaluate hash = true
end

/-! ## Proofs -/

attribute [local irreducible] Outer.check
namespace Once.Proof
open Final.Proof
theorem unlistedAt {x : Picked} (unlisted : x.setup.Unlisted) : x.files.Unlisted := by revert unlisted; obtain ⟨⟨⟨_, _, _ | _⟩, _⟩, _⟩ := x <;> exact id
end Once.Proof
namespace Rooms.Once.Proof
open Final.Once.Proof Final.Keyed.Proof Rooms.Proof Rooms.Keyed.Proof
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.FormedOnce)
include formed
theorem batchUnder (bytes cs) (π : rooms.KeyedProof) : (rooms.outerUnder bytes).batch cs π = ((rooms.setup π.1.1.1).outerUnder (bytes.at π.1.1.1)).batch cs ((π.1.1.2, π.1.2), π.2) := by
  let i := π.1.1.1; let A := (rooms.setup i).sealedKernel (bytes.at i); let S := rooms.roomUnder bytes i; let m : S.Mode := (π.1.1.2, π.1.2); let K := ((rooms.setup i).sealingUnder (bytes.at i)).key m (π.2.1.take A.ownLength)
  have same b y : (((rooms.setup 0).sealedKernel (bytes.at 0)).halfAt b y).SameOnce (A.halfAt b y) := by
    have k := shared rooms 0 i b y; have x := k.texts; simp only [Prod.mk.injEq] at x
    cases b <;> exact ⟨k.1, by simp only [Prod.mk.injEq]; exact ⟨x.1, x.2.1, x.2.2.1, rfl, rfl⟩, k.3, k.4, k.5⟩
  have e := Guarded.packed_same ((Final.Proof.checked (rooms.accepted 0)).1.renamed ..) ((Final.Proof.checked (rooms.accepted i)).1.renamed ..) (Spun.formedOnceNamed _ (formed.2 0).1.2.1) (Spun.formedOnceNamed _ (formed.2 i).1.2.1) same A.ownLength (rooms.sealed bytes 0).onceFrame
  have frames : (rooms.sealed bytes i).onceFrame = (rooms.sealed bytes 0).onceFrame := funext fun g => by
    have := congrFun (formed.2 i).2 g
    cases g <;> exact congrArg (bytes.onceFrames.elim · _) this
  have := onceUnder bytes (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch m) (O.layout fun _ => S.spun.batch m) ()
    (Paths.resolve P.toProtocol P.links (A.onceAtPacked A.ownLength π.2.1) cs π.2.2.1 π.2.2.2 >>= fun q => Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs q.1 q.2 : Check (Bytes × System.Outcome HashCore.F128.p128))) i
  simp only [Outer.batch, Outer.front, bind_assoc, outerUnder, outerBy]
  erw [e.1, e.2, ← frames]
  exact congrArg (fun x => _ >>= fun _ => _ >>= fun _ => x) this.symm
end Rooms.Once.Proof
end KL.Final
