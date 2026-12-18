-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRequestAny
import Proofs.Picked.Untold

/-! The implementation's game for brought files, where slots are read under the commitment that the proof names. -/

noncomputable section
namespace Proofs.Core
open KL KL.Final KL.Final.Once KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical

abbrev only (π : Once.bitCheckOfAnyFiles.ClientFiles ⊕ Empty) : Once.bitCheckOfAnyFiles.ClientFiles := π.elim id Empty.elim

def ownBitCheck (A : Type) : BitCheck A where
  ClientFiles := Once.bitCheckOfAnyFiles.ClientFiles ⊕ Empty
  Shared := Once.bitCheckOfAnyFiles.Shared
  Evidence := List Bytes
  Reading := Σ picked : Brings, Commitment × Option (Option (picked.1.files.Places × ℕ))
  shared π := Once.bitCheckOfAnyFiles.shared (only π)
  slot π := number (((only π).2.2.2.1.client.drop 1).take 4)
  check c p o π := Once.bitCheckOfAnyFiles.check (c.1, c.1) p o (only π)
  read commitments shared evidence := do
    let tied ← tie shared.1
    let readings : ℕ → Option (shared.1.1.files.Places × ℕ) ← shared.1.1.files.onceBitCheckSome.read (commitments.1, shared.2.2.2.1.safeguardCommitment) shared.2 evidence
    pure fun slot => some ⟨shared.1, shared.2.2.2.1.safeguardCommitment, some (if tied then readings slot else none)⟩

def TrueUnder {A} (weights : ∀ picked : Final.Picked, Option picked.files.Weights) (safeguard : List Commitment × ∀ picked : Final.Picked, Commitment → Option picked.files.Safeguard)
    (prompt output : List Token) (r : (ownBitCheck A).Reading) : Prop :=
  ∃ w ∈ weights r.1, r.1.1.files.ValidOutput w prompt output ∧ ∀ read ∈ r.2.2, r.2.1 ∈ safeguard.1 → ∃ s ∈ safeguard.2 r.1 r.2.1, ∀ x ∈ read, r.1.1.files.IsVerdict w s prompt output x.2

theorem tie_who (π) : tie (Brought.who π).1.1.1.1 = tie π.1.1 := rfl

theorem rule_idle {α} (a : DeterministicOracleAlgorithm α) {h} (k : endRule.on h = h) : (a.underRule endRule).evaluate h = a.evaluate h := by rw [evaluate_underRule, k]

theorem ownSlots {A} (told : A → List Commitment) {l} (count : ∀ a, (told a).length ≤ l) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    VerdictsSoundAdaptiveAtEach (ownBitCheck A) variants (fun commitment log => some (·.weights commitment log)) (fun a log => some (told a, (·.safeguard · log)))
      TrueUnder (OnRequests.errorForBrought (l - 1)) := by
  have all := (Brought.roster (P := Brought.program) Brought.placed rfl).besideUntold (J := Empty) (fun j => j.elim) Final.Proof.rare few (Brought.brief (P := Brought.program) Brought.placed rfl) (fields := 43)
    Brought.narrowed (tie ·.1.1.1.1) (fun q => Brought.tie_few _) Brought.opensAt (t := l - 1 - 6)
    (F := Once.bitCheckOfAnyFiles.ClientFiles) told (fun a => (count a).trans (by omega)) (fun c π => (c.1, π.2.2.2.1.safeguardCommitment)) (fun _ _ => .head _) (X := Empty) (fun _ x => x.elim) Brought.who (·.2.2.2)
    (fun π r => (⟨π.1, π.2.2.2.1.safeguardCommitment, r.map (·.map (π.2.1.1, ·))⟩ : (ownBitCheck A).Reading)) (fun x => x.elim) (shared := (ownBitCheck A).shared) (slot := fun π => number (((only π).2.2.2.1.client.drop 1).take 4))
    (check := fun c p o π => do pure ((← tie (only π).1) && (← ((only π).1.1.files.outer.check false c.1 p o (only π).2).run).isSome))
    (read := fun c s e => do
      let t ← tie s.1
      let r ← (s.1.1.files.outer.bitCheckSome false).read (c.1, s.2.2.2.1.safeguardCommitment) s.2 e
      pure fun slot => some ⟨s.1, s.2.2.2.1.safeguardCommitment, some (if t then r slot else none)⟩)
    (e := fun c log => some fun x : Final.Picked => x.weights c log) (e' := fun a log => some (told a, fun (x : Final.Picked) c => x.safeguard c log)) (IsRight := TrueUnder (A := A)) (fun π => congrArg (fun x : ProofFiles => number ((x.client.drop 1).take 4)) (Eq.refl π.2.2.2.1)) (fun h c p o π => ?_)
    (fun h c π e slot => ?_) (fun _ _ x => x.elim) (fun c log π p o r w a b k => ?_) fun _ x => x.elim
  · simp only [Fintype.card_empty, zero_add, Nat.cast_one, one_mul] at all
    refine (Final.Proof.offRule (A := ownBitCheck A) all fun h k => by
      simp only [ownBitCheck, Once.bitCheckOfAnyFiles, PublicFiles.onceBitCheckSome, PublicFiles.onceVerify, BitCheck.underRule, evaluate_bind, evaluate_pure, evaluate_underRule, k]; exact ⟨fun _ _ _ _ => trivial, fun c x y => funext fun slot => congrArg (fun u : ℕ → Option (x.1.1.files.Places × ℕ) =>
        (some ⟨x.1, x.2.2.2.1.safeguardCommitment, some (if (tie x.1.1).evaluate h = true then u slot else none)⟩ : Option (ownBitCheck A).Reading))
        (rule_idle ((x.1.1.files.outer.bitCheckSome false).read (c.1, x.2.2.2.1.safeguardCommitment) x.2 y) k)⟩).fromOne fun q n _ => OnRequests.Proof.summedBrought (by norm_num)
  · simp only [evaluate_bind, evaluate_pure, tie_who]
    change ((tie π.1).evaluate h && _) = _
    cases t : (tie π.1).evaluate h; · exact (Bool.false_and _).trans (Bool.false_and _).symm
    exact congrArg (true && Option.isSome ·) ((Brought.checkedAt π t).1 ..).symm
  · simp only [evaluate_bind, evaluate_pure, tie_who]
    refine congrArg (fun x => some (⟨π.1, π.2.2.2.1.safeguardCommitment, x⟩ : (ownBitCheck A).Reading)) ?_
    rw [if_pos True.intro, Option.map_some]
    refine congrArg some ?_
    change (if (tie π.1.1).evaluate h = true then _ else _) = _
    by_cases t : (tie π.1.1).evaluate h = true; swap; · rw [if_neg t, if_neg t]; rfl
    rw [if_pos t, if_pos t, (Brought.checkedAt π t).2.2]
    simp only [Paths.Outer.bitCheckSome, evaluate_bind, evaluate_pure]
    rfl
  · have e := Brought.found (x := π.1.1) |>.1 b.1 ((Brought.extracted (Brought.who π)).1 a)
    refine ⟨_, rfl, _, rfl, w, e, (Brought.extracted (Brought.who π) (c := default) (log := [])).2.2 b.2, fun _ q named => ?_⟩
    obtain ⟨u, z, rfl⟩ := Option.map_eq_some_iff.1 q; obtain ⟨t, s, b, k⟩ := k u z named
    refine ⟨s, Brought.found (x := π.1.1) |>.2 t ((Brought.extracted (Brought.who π)).2.1 b), fun _ q => ?_⟩
    obtain ⟨v, z, rfl⟩ := Option.map_eq_some_iff.1 q; exact (Final.Proof.right_iff ..).1 (k v z)

end Proofs.Core
