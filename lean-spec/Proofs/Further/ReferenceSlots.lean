-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.OwnSlots

/-! The game for brought files, where each proof names one of several commitments to weights. -/

noncomputable section
set_option maxRecDepth 20000
namespace Proofs.Further.Reference
open KL KL.Final KL.Final.Once KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference Proofs.Core
open scoped ENNReal Classical
variable {m : ℕ}

abbrev Files := Once.bitCheckOfAnyFiles.ClientFiles
abbrev sole (π : (Fin m × Files) ⊕ Empty) : Fin m × Files := π.elim id Empty.elim

def siteBitCheck (m : ℕ) (A : Type) : BitCheck ((Fin m → Commitment) × A) where
  ClientFiles := (Fin m × Files) ⊕ Empty
  Shared := Fin m × (ownBitCheck A).Shared
  Evidence := List Bytes
  Reading := Fin m × (ownBitCheck A).Reading
  shared π := ((sole π).1, (ownBitCheck A).shared (.inl (sole π).2))
  slot π := (ownBitCheck A).slot (.inl (sole π).2)
  check c p o π := (ownBitCheck A).check (c.2.1 (sole π).1, c.2.2) p o (.inl (sole π).2)
  read c s e := do let r ← (ownBitCheck A).read (c.2.1 s.1, c.2.2) s.2 e; pure fun slot => (r slot).map (s.1, ·)

theorem siteSlots {A} (told : A → List Commitment) {l} (count : ∀ a, (told a).length ≤ l) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    VerdictsSoundAdaptiveAtEach (siteBitCheck m A) variants (fun _ log => some log) (fun a _ => some a)
      (fun log a p o r => TrueUnder (A := A) (·.weights (a.1 r.1) log) (told a.2, (·.safeguard · log)) p o r.2) (OnRequests.errorForBrought (l + m - 1)) := by
  have all := (Brought.roster (P := Brought.program) Brought.placed rfl).besideUntold (J := Empty) (fun j => j.elim) Final.Proof.rare few (Brought.brief (P := Brought.program) Brought.placed rfl) (fields := 43)
    Brought.narrowed (tie ·.1.1.1.1) (fun q => Brought.tie_few _) Brought.opensAt (t := l + m - 1 - 6)
    (F := Fin m × Files) (A := (Fin m → Commitment) × A) (fun a => told a.2 ++ .ofFn a.1) (fun a => by have := count a.2; rw [List.length_append, List.length_ofFn]; omega)
    (fun c π => (c.2.1 π.1, π.2.2.2.2.1.safeguardCommitment)) (fun _ _ => .tail _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨_, rfl⟩))) (X := Empty) (fun _ x => x.elim) (Brought.who ·.2) (·.2.2.2.2)
    (fun π r => ((π.1, ⟨π.2.1, π.2.2.2.2.1.safeguardCommitment, r.map (·.map (π.2.2.1.1, ·))⟩) : (siteBitCheck m A).Reading)) (fun x => x.elim) (shared := (siteBitCheck m A).shared) (slot := fun π => number (((sole π).2.2.2.2.1.client.drop 1).take 4))
    (check := fun c p o π => do pure ((← tie (sole π).2.1) && (← ((sole π).2.1.1.files.outer.check false (c.2.1 (sole π).1) p o (sole π).2.2).run).isSome))
    (read := fun c s e => do
      let t ← tie s.2.1
      let r ← (s.2.1.1.files.outer.bitCheckSome false).read (c.2.1 s.1, s.2.2.2.2.1.safeguardCommitment) s.2.2 e
      pure fun slot => some (s.1, ⟨s.2.1, s.2.2.2.2.1.safeguardCommitment, some (if t then r slot else none)⟩))
    (e := fun _ log => some log) (e' := fun a _ => some a) (IsRight := fun log a p o r => TrueUnder (A := A) (·.weights (a.1 r.1) log) (told a.2, (·.safeguard · log)) p o r.2)
    (fun π => congrArg (fun x : ProofFiles => number ((x.client.drop 1).take 4)) (Eq.refl π.2.2.2.2.1)) (fun h c p o ⟨i, π⟩ => ?_)
    (fun h c ⟨i, π⟩ e slot => ?_) (fun _ _ x => x.elim) (fun c log ⟨i, π⟩ p o r w a b k => ?_) fun _ x => x.elim
  · simp only [Fintype.card_empty, zero_add, Nat.cast_one, one_mul] at all
    refine (Final.Proof.offRule (A := siteBitCheck m A) all fun h k => by
      simp only [siteBitCheck, ownBitCheck, Once.bitCheckOfAnyFiles, PublicFiles.onceBitCheckSome, PublicFiles.onceVerify, BitCheck.underRule, evaluate_bind, evaluate_pure, evaluate_underRule, k]; exact ⟨fun _ _ _ _ => rfl, fun c x y => funext fun slot => congrArg (fun u : ℕ → Option (x.2.1.1.files.Places × ℕ) =>
        (some (x.1, ⟨x.2.1, x.2.2.2.2.1.safeguardCommitment, some (if (tie x.2.1.1).evaluate h = true then u slot else none)⟩) : Option (siteBitCheck m A).Reading))
        (rule_idle ((x.2.1.1.files.outer.bitCheckSome false).read (c.2.1 x.1, x.2.2.2.2.1.safeguardCommitment) x.2.2 y) k)⟩).fromOne fun q n _ => OnRequests.Proof.summedBrought (by norm_num)
  · simp only [evaluate_bind, evaluate_pure, tie_who]
    change ((tie π.1).evaluate h && _) = _
    cases t : (tie π.1).evaluate h; · exact (Bool.false_and _).trans (Bool.false_and _).symm
    exact congrArg (true && Option.isSome ·) ((Brought.checkedAt π t).1 ..).symm
  · simp only [evaluate_bind, evaluate_pure, tie_who]
    refine congrArg (fun x => some ((i, ⟨π.1, π.2.2.2.1.safeguardCommitment, x⟩) : (siteBitCheck m A).Reading)) ?_
    rw [if_pos True.intro, Option.map_some]
    refine congrArg some ?_
    change (if (tie π.1.1).evaluate h = true then _ else _) = _
    by_cases t : (tie π.1.1).evaluate h = true; swap; · rw [if_neg t, if_neg t]; rfl
    rw [if_pos t, if_pos t, (Brought.checkedAt π t).2.2]
    simp only [Paths.Outer.bitCheckSome, evaluate_bind, evaluate_pure]
    rfl
  · have e := Brought.found (x := π.1.1) |>.1 b.1 ((Brought.extracted (Brought.who π)).1 a)
    refine ⟨_, rfl, _, rfl, w, e, (Brought.extracted (Brought.who π) (c := default) (log := [])).2.2 b.2, fun _ q named => ?_⟩
    obtain ⟨u, z, rfl⟩ := Option.map_eq_some_iff.1 q; obtain ⟨t, s, b, k⟩ := k u z (List.mem_append_left _ named)
    refine ⟨s, Brought.found (x := π.1.1) |>.2 t ((Brought.extracted (Brought.who π)).2.1 b), fun _ q => ?_⟩
    obtain ⟨v, z, rfl⟩ := Option.map_eq_some_iff.1 q; exact (Final.Proof.right_iff ..).1 (k v z)

end Proofs.Further.Reference
