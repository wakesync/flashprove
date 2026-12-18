-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceWrong.lean: one-time files checked alone under their keys, and what a cheater wins against the verifier of KL/PathsOuter. After KL/PathsSchemeSound. -/
import KL.PathsOuter
import KL.PathsSchemeSound
noncomputable section
namespace KL.Paths
open FlashProve FlashProve.Compiler VerifiableInference
variable {N A Mode Tag W S : Type} [DecidableEq N]
/-- A one-time file alone, under its key if it has one. -/
def Once.lone (K : Option (Once N)) (part : Committed N A) (pieces : List Bytes) (c : Commitment) (file : Bytes) : Check (Bytes × Bytes × Bytes) := do
  let string ← drawString pieces
  K.elim (part.first string c file none) (·.first part string c file)
def Once.perhaps (K : Option (Once N)) (part : Committed N A) (pieces : List Bytes) (c : Commitment) (file : Option Bytes) : Check Unit := file.elim (pure ()) fun f => Once.lone K part pieces c f >>= fun _ => pure ()
namespace Outer
variable {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes)
/-- The checks of all seals, batch and client, and then what the files of some slots read. -/
def all (cs : Commitment × Commitment) (prompt output : List Token) (proof : Y.Proof) (evidence : List Bytes) : Check (List (Option (ℕ × ℕ))) :=
  Y.batch cs proof >>= fun found => asClient _ false prompt output proof.2.2.1.client found >>= fun _ => liftM ((evidence.take (modes.at proof.1).slots).mapM fun file => ((modes.at proof.1).slotRead found file).run)
/-- One-time files pass under seals that are taken and nothing is extracted, or a request passes and is wrong. -/
def Wrong (takes : (Bool → Indexed Tag) → Check Unit) (part : Committed modes.Name S) (e : Commitment → QueryLog → Option W) (e' : Commitment → QueryLog → Option S) (Valid : Mode → W → List Token → List Token → Prop)
    (IsVerdict : Mode → W → S → List Token → List Token → ℕ → Prop) (h : Hash) (c : Commitment × Commitment) (log : QueryLog) : ((Bool → Indexed Tag) × Option Bytes × Option Bytes) ⊕ List Token × List Token × Y.Proof × List Bytes → Prop
  | .inl (seals, a, b) => (Check.at h (takes seals) = some () ∧ Check.at h (Once.perhaps (Y.keys seals).1 modes.model modes.randomString c.1 a) = some () ∧ Check.at h (Once.perhaps (Y.keys seals).2 part modes.randomString c.2 b) = some ()) ∧
      ¬((a.isSome → (e c.1 log).isSome) ∧ (b.isSome → (e' c.2 log).isSome))
  | .inr (p, o, π, y) => π.2.2.1.safeguardCommitment = c.2 ∧ ∃ found ∈ Check.at h (Y.all c p o π y), ¬∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log,
      Valid π.1.1 w p o ∧ ∀ v, some (number ((π.2.2.1.client.drop 1).take 4), v) ∈ found → IsVerdict π.1.1 w g p o v
end Outer
/-- The check of the seals of both one-time programs. It reads tags and seals alone. -/
def takeBoth (take : Bool → Tag × Bytes → Check Unit) (seals : Bool → Indexed Tag) : Check Unit :=
  take false ((seals false).tag, (seals false).sealed) >>= fun _ => take true ((seals true).tag, (seals true).sealed)
end KL.Paths
