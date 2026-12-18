-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RequestSound
import Proofs.Compiler.Requests
import Proofs.Keyed.Outer

/-! The page's checks of requests are the implementation's. -/

noncomputable section
namespace Statements.HolographicProtocol.Outers
open FlashProve KL.Paths
local notation "srcCheck" => FlashProve.Compiler.Check.at
variable {M W G : Type} {P : HolographicProtocol} {p} {m : M} {modes : Compiler.Modes (M × KL.Tag) W G ℕ} {Y : Outer modes} (k : P.Outers p m modes Y) (h : Hash)
include k

theorem withoutTexts_iff (C C' b key files) : (decides (P.checkWithoutMessages C C' b (p, key, files))).evaluate h = true ↔
    srcCheck (ruledHash h) (Y.verifyCommitted (C, C') b.slot b.bits (P.outerProof m (p, key, files)) b.opening) = some () := by
  rw [checkWithoutTexts_iff, k.evidence_eq h _ _ _ _ files.slotString, Outer.committed_iff]; rfl

theorem checkAll_iff {allows : M → List Token → Bool} (allowed : ∀ x, P.Allows p x ↔ allows m x) (C C' r key files opening) :
    (decides (P.checkAll C C' r (p, key, files) opening)).evaluate h = true ↔
    srcCheck (ruledHash h) (Y.verifyRequest allows (C, C') ⟨r.score :: r.prompt, r.output, r.bits⟩ (P.outerProof m (p, key, files)) opening) = some () := by
  rw [Statements.checkAll_iff, Outer.verify_iff, k.withoutTexts_iff, HolographicProtocol.verify, evaluate_workRuled, k.check_eq, allowed, and_assoc, Option.isSome_iff_exists, slotNumber, number_eq_old]
  exact and_congr_right' (and_congr_right' (and_congr_left' ⟨fun ⟨_, e⟩ => e, fun e => ⟨_, e⟩⟩))

theorem checkAll_eq {allows : M → List Token → Bool} (allowed : ∀ x, P.Allows p x ↔ allows m x) (C C' r key files opening) :
    (decides (P.checkAll C C' r (p, key, files) opening)).evaluate h =
    (((Y.verifier allows).underRule Compiler.endRule).verify (C, C') ⟨r.score :: r.prompt, r.output, r.bits⟩ (P.outerProof m (p, key, files), opening)).evaluate h :=
  Bool.eq_iff_iff.2 ((k.checkAll_iff h allowed ..).trans (.symm ((Eq.congr_left (Src.evaluate_endRuled ..)).trans (Outer.verifier_iff _ _ _ _ _ (_, opening)))))

end Statements.HolographicProtocol.Outers
