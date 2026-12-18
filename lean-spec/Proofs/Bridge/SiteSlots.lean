-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Kin

/-! The implementation's game for fixed programs, where each proof names one of several commitments to weights. -/

noncomputable section
set_option maxRecDepth 20000
namespace Proofs.Closed
open KL KL.Final KL.Final.Once.Proof KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open KL.Final.Keyed.Proof (Brought Seat)
open scoped ENNReal Classical
variable {J : Type} {f : J → Final.Setup} {m : ℕ}

variable (f m) in
def siteCheck (A : Type) : BitCheck ((Fin m → Commitment) × A) where
  ClientFiles := (Fin m × Brought f) ⊕ Empty
  Shared := Fin m × Brought f
  Evidence := List Bytes
  Reading := Fin m × (kinCheck f A).Reading
  shared π := π.elim id Empty.elim
  slot π := number (((π.elim id Empty.elim).2.2.2.2.1.client.drop 1).take 4)
  check c p o π := let π := π.elim id Empty.elim; do pure (← ((f π.2.1).outer.check false (c.2.1 π.1) p o π.2.2).run).isSome
  read c π y := do
    let r ← ((f π.2.1).outer.bitCheckSome false).read (c.2.1 π.1, π.2.2.2.2.1.safeguardCommitment) π.2.2 y
    pure fun slot => some (π.1, ⟨π.2.1, π.2.2.2.2.1.safeguardCommitment, r slot⟩)

attribute [local irreducible] PublicFiles.outer in
theorem siteSlots (kin : Kin f) {A} (told : A → List Commitment) {l} (count : ∀ a, (told a).length ≤ l) :
    VerdictsSoundAdaptiveAtEach ((siteCheck f m A).underRule endRule) ([·]) (fun _ log => some log) (fun a _ => some a)
      (fun log a p o r => TrueIn (f := f) (A := A) (fun j => (f j).extractor (a.1 r.1) log) (told a.2, fun j c => (f j).safeguardExtractor c log) p o r.2) (OnRequests.errorForBrought (l + m - 1)) := by
  obtain ⟨wide, front, fronts, e, R⟩ := roster kin (total := perCheck) fun j => (Final.Proof.checked (f j).accepted).1.count.1
  have all := R.besideUntold (J := Empty) (fun j => j.elim) Final.Proof.rare (variants := ([·])) (n := 42) (fun _ => by simp) (fun q _ _ _ => (brief kin q).few ..) (fields := 43)
    (fun _ => (show _ ≤ 1 from le_rfl).trans (by decide)) (fun _ => pure true) (tests := 138) (fun _ => Counted.done trivial) (fun _ _ _ _ _ _ => trivial) (t := l + m - 1 - 6)
    (F := Fin m × Brought f) (A := (Fin m → Commitment) × A) (fun a => told a.2 ++ .ofFn a.1) (fun a => by have := count a.2; rw [List.length_append, List.length_ofFn]; omega)
    (fun c π => (c.2.1 π.1, π.2.2.2.2.1.safeguardCommitment)) (fun _ _ => .tail _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨_, rfl⟩))) (X := Empty) (fun _ x => x.elim) (seat f ·.2) (·.2.2.2.2)
    (fun π r => ((π.1, ⟨π.2.1, π.2.2.2.2.1.safeguardCommitment, r.join.map (π.2.2.1.1, ·)⟩) : (siteCheck f m A).Reading)) (fun x => x.elim) (shared := (siteCheck f m A).shared) (slot := (siteCheck f m A).slot)
    (check := (siteCheck f m A).check) (read := (siteCheck f m A).read) (e := fun _ log => some log) (e' := fun a _ => some a)
    (IsRight := fun log a p o r => TrueIn (f := f) (A := A) (fun j => (f j).extractor (a.1 r.1) log) (told a.2, fun j c => (f j).safeguardExtractor c log) p o r.2)
    (fun _ => rfl) (fun h c p o ⟨i, π⟩ => ?_) (fun h c ⟨i, π⟩ y slot => ?_) (fun _ _ x => x.elim) (fun c log ⟨i, π⟩ p o r w a b k => ?_) fun _ x => x.elim
  · simp only [Fintype.card_empty, zero_add, Nat.cast_one, one_mul] at all
    exact (Final.Proof.offRule (A := (siteCheck f m A).underRule endRule) all fun h k => ⟨fun _ _ _ _ => Core.rule_idle _ k, fun _ _ _ => Core.rule_idle _ k⟩).fromOne
      fun q n _ => OnRequests.Proof.summedBrought (by norm_num)
  · obtain rfl := e π.1
    exact (evaluate_bind ..).trans (congrArg _ (.trans (Check.at_bind ..) (.symm ((Check.at_bind ..).trans (congrArg (Option.bind · _) (batch_at kin h _ π))))))
  · obtain rfl := e π.1
    refine (congrFun (evaluate_bind ..) slot).trans (congrArg (fun x => some ((i, ⟨π.1, π.2.2.2.1.safeguardCommitment, x⟩) : (siteCheck f m A).Reading)) ?_)
    rw [if_pos rfl, if_pos (show (pure true : DeterministicOracleAlgorithm Bool).evaluate h = true from rfl), AnyFiles.Member.opened, Check.at_bind, batch_at kin h _ π]
    exact (congrFun (evaluate_bind ..) slot).trans (congrArg (Option.map _ <| Option.bind · _) (Check.at_bind ..))
  · refine ⟨_, rfl, _, rfl, w, a, (Final.Proof.relation_iff _ w π.2.1.1 p o).1 b.2, fun _ q named => ?_⟩
    obtain ⟨v, z, rfl⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨-, s, d, k⟩ := k _ (Option.join_eq_some_iff.1 z) (List.mem_append_left _ named)
    exact ⟨s, d, (Final.Proof.right_iff ..).1 (k v rfl)⟩

end Proofs.Closed
