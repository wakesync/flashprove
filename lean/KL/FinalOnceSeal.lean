-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceSeal.lean: klv seal's check of a one-time program's seal takes what the verifier under keys takes, and so the honest seal. -/
import KL.FinalKeyedSeal
import KL.FinalOnceSystem
namespace KL.Final.Once
open KL.Klv KL.Hash FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
variable {files : PublicFiles} (formed : files.FormedOnce) {guard : Bool} (has : files.kernel.hasIndex guard) {a : ByteArray}
include formed has
/-- **klv's check takes each seal that the verifier under keys takes.** -/
theorem takenSealPasses {tag} (taken : Check.at (hashBy true) (files.kernel.takeOnce files.onceFrame guard (tag, L a)) = some ()) : let T := files.schedules; let h := bif guard then T.guard else T.model
    Seal.checkOnce T.kinds {} h.slim.part h.data (files.kernel.stack guard).onceDefined h.indexFrame a := by
  intro T h
  have F := formed.2.1.1 guard has
  simp only [Guarded.takeOnce, has, if_true, System.unsealsOnce, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at taken
  obtain ⟨_, -, _, ⟨⟨-, point⟩, -⟩, ⟨-, long, right⟩, -⟩ := taken
  refine Seal.checkOnce_of F.sizes (Keyed.Proof.nodup (Act.opsOf_sane ..)) ((by simp [L] : (L a).length = a.size).symm.trans long) (by cases guard <;> exact point) (G := files.kernel.toGround) rfl (fun i m => ?_)
    ((Function.update_of_ne (by decide) ..).trans (Function.update_self ..)) right
  rw [Function.update_of_ne (F.off m).2, Function.update_of_ne (F.off m).1, F.seen_reads 0 0 i m]
  obtain ⟨_, _, _ | _⟩ := files <;> cases guard <;> rfl
/-- **So it takes the honest indexer's seal.** -/
theorem honestSealPasses (made : L a = (files.outer.make.evaluate (hashBy true) guard).sealed) : let T := files.schedules; let h := bif guard then T.guard else T.model
    Seal.checkOnce T.kinds {} h.slim.part h.data (files.kernel.stack guard).onceDefined h.indexFrame a :=
  takenSealPasses formed has (tag := (files.outer.make.evaluate (hashBy true) guard).tag) (by
    rw [made, Guarded.takeOnce, if_pos has, show files.outer.make.evaluate (hashBy true) guard = _ from Guarded.made_eq (has := has) ..]
    exact ((formed.2.1.1 guard has).honest (files.onceFrame guard) (hashBy true)).2.1)
end KL.Final.Once
