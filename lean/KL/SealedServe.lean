-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SealedServe.lean: lemmas under KL/FinalSealed‡. After KL/FinalServe. -/
import KL.SealedSystem
namespace KL.Final.Proof
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted PublicFiles
open scoped ENNReal NNRat Classical
noncomputable def linkedOf (S : Spun p128) (m : S.Mode) := (Iop.Family.modes (T := S.kinds S.bareKinds id) S.strings S.spun).linked m
theorem linkedOf_eq (files : PublicFiles) (bytes m) : (files.sealed bytes).protocols.linked (Places.sealed m bytes) = linkedOf (files.sealedKernel bytes) m :=
  have k {S S' : Spun p128} (e : S = S') {m m'} (h : m ≍ m') : linkedOf S' m' ≍ linkedOf S m := by cases e; cases h; rfl
  eq_of_heq (k (files.sealedKernel_eq bytes) (by obtain ⟨_, _, _ | _⟩ := files <;> rfl))
def Opened {W S} (P : LinkedProtocol W S ℕ) (w : W) (s : S) (h : Hash) (c c' : Commitment) : Prop :=
  (∃ r, c = (P.model.commit P.randomString w r).evaluate (endRule.on h)) ∧ ∀ part ∈ P.safeguard, ∃ r, c' = (part.commit P.randomString s r).evaluate (endRule.on h)
theorem opens_files {files : PublicFiles} {m P w s h c c'} (e : files.protocols.linked m = P) (k : Opened P w s h c c') : files.Opens s w h (c, c') := by
  subst e; obtain ⟨⟨r, a⟩, b⟩ := k; obtain ⟨r', b⟩ := b _ rfl
  exact ⟨⟨r, a.trans (evaluate_underRule ..).symm⟩, r', b.trans (evaluate_underRule ..).symm⟩
variable {setup : Setup} (provider : Provider setup) (bytes : Seal)
theorem opens_under {s w h c c'} (k : (setup.sealedKernel bytes).Opens provider.planned (provider.tables.named _) (w, s) (endRule.on h) c c') : (setup.sealed bytes).Opens s w h (c, c') :=
  have one {S : Spun p128} {H W x} (k : S.Opens H W x (endRule.on h) c c') (m) : Opened (linkedOf S m) x.1 x.2 h c c' := let ⟨⟨r, a⟩, b⟩ := k; let ⟨t, b⟩ := b m
    ⟨⟨((S.staff H W).randomness r, ((S.lots H).salts r).1), a m⟩, by rintro _ ⟨⟩; exact ⟨(t.1, t.2.1), b⟩⟩
  opens_files (linkedOf_eq setup bytes provider.somePlaces) (one k _)
theorem plannedAll : setup.kernel.Planned provider.planned provider.tables provider.plans.certs provider.plans.tails ∧ 0 < setup.kernel.classes := by
  obtain ⟨⟨a, b, d, e⟩, -⟩ := honest_plain (S := setup.kernel) (planned provider) rfl rfl rfl
  exact ⟨⟨a, b, ⟨(of_decide_eq_true (Bool.and_eq_true_iff.1 (planned provider)).2).1.1, d⟩, provider.meets, e⟩, (by decide : 0 < 42).trans_eq (facts setup).1.symm⟩
end KL.Final.Proof
