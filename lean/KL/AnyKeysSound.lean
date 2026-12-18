-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyKeysSound.lean: lemmas under KL/FinalAnyKeys, soundness. A check errs as the worst of any family of programs. After KL/RoomsKit and KL/RoomsProof. -/
import KL.AnyKeysServe
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
namespace Final.Keys
open KL.Klv KL.Bridge KL.Ends HashCore.F128
open Rooms (collisions)
open Rooms.Proof (more)
variable {Name : Type} (keys : Keys Name)
/-- Batches under different keys start from different bytes (in files that the verifier reads these hold digests of the programs), and masks have at most 32 lengths. -/
structure Apart : Prop where
  apart : ∀ key other, let a := (keys.files key).schedules.describe; let b := (keys.files other).schedules.describe; a = b ∨ keys.shared key ∧ a <+: b → key = other
  lengths : ∃ lengths : List ℕ, lengths.length ≤ 32 ∧ ∀ key, 16 * volume (keys.setup key).kernel.maskShape ∈ lengths
namespace Proof
variable {keys} (told : keys.Apart)
include told
theorem apart : Function.Injective fun m : keys.Places => (keys.setup m.1).kernel.describe m.2 := by
  have starts {f : PublicFiles} (m : f.Places) : ∃ x, f.kernel.describe m = f.schedules.describe ++ x ∧ (f.shared ∨ x = []) := by
    obtain ⟨_, _, _ | _⟩ := f; exacts [⟨_, (List.append_nil _).symm, .inr rfl⟩, ⟨_, rfl, .inl rfl⟩]
  have one {i j} {x y} (a : keys.shared i ∨ x = []) (e : (keys.files i).schedules.describe ++ x = (keys.files j).schedules.describe ++ y) (k : (keys.files i).schedules.describe <+: (keys.files j).schedules.describe) : i = j :=
    told.apart i j (a.symm.imp (fun z => k.eq_of_length_le (by have := congrArg List.length e; simp [z] at this; omega)) (⟨·, k⟩))
  rintro ⟨i, m⟩ ⟨j, n⟩ h
  obtain ⟨x, e, a⟩ := starts m; obtain ⟨y, e', b⟩ := starts n; have k := e.symm.trans (h.trans e')
  cases (List.prefix_or_prefix_of_prefix ⟨_, k⟩ ⟨_, rfl⟩).elim (one a k) fun z => (one b k.symm z).symm
  exact congrArg _ (Final.Proof.apart _ h)
end Proof
end Final.Keys
end KL
