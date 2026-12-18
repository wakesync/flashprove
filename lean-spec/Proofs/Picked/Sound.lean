-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRequestAny
import Proofs.Games.Soundness
import Proofs.Picked.Several
import Proofs.Picked.Transfer
import Proofs.Picked.Untold

open scoped Proofs.Conditions

/-! Soundness for picked verifier descriptions, from the implementation's roster of brought files. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Picked
open Statements Proofs.Games
open VerifiableInference (BitCheck VerdictsSoundAdaptiveAtEach)

section
variable {Files : Type} (A : Type) (test : Files → DeterministicAlgorithm Bool) (P : Files → HolographicProtocol)

abbrev Sent : Type := Σ F, (P F).Proof
abbrev only : Sent P ⊕ Empty → Sent P := Sum.elim id Empty.elim

/-- The page's game as a bit check of the implementation. A reading says which proof it is of. -/
def bitCheck : BitCheck A where
  ClientFiles := Sent P ⊕ Empty
  Shared := Sent P
  Evidence := List Bytes
  Reading := Sent P × Option (Option ℕ)
  shared := only P
  slot π := number_old (((only P π).2.2.2.slotString.drop 1).take 4)
  check c x y π := DeterministicAlgorithm.toSrc do pure ((← test (only P π).1) && (← (P _).verify c.1 x y (only P π).2))
  read c π evidence := DeterministicAlgorithm.toSrc do
    let passed ← test π.1
    let reading ← (P π.1).readOpenings (c.1, π.2.2.2.safeguardCommitment) π.2 evidence false
    pure fun slot => some (π, some (if passed then reading slot else none))

def Reads (E : ∀ F, Option (P F).Weights) (E' : List Commitment × ∀ F, Commitment → Option (P F).Safeguard) (x y : List Token) (r : Sent P × Option (Option ℕ)) : Prop :=
  ∃ w ∈ E r.1.1, (P r.1.1).ValidOutput w x y ∧ ∀ u ∈ r.2, r.1.2.2.2.safeguardCommitment ∈ E'.1 →
    ∃ g ∈ E'.2 r.1.1 r.1.2.2.2.safeguardCommitment, ∀ v ∈ u, v = (P r.1.1).bits r.1.2.1 w g x y

theorem check_at (h c x y) (π : Sent P) : ((bitCheck A test P).check c x y (.inl π)).evaluate h = ((test π.1).evaluate h && ((P π.1).verify c.1 x y π.2).evaluate h) :=
  (DeterministicAlgorithm.evaluate_toSrc ..).trans (by simp)

theorem read_at (h c) (π : Sent P) (evidence : List Bytes) : ((bitCheck A test P).read c π evidence).evaluate h = fun slot =>
    some (π, some (if (test π.1).evaluate h then ((P π.1).readOpenings (c.1, π.2.2.2.safeguardCommitment) π.2 evidence false).evaluate h slot else none)) :=
  (DeterministicAlgorithm.evaluate_toSrc ..).trans ((DeterministicAlgorithm.evaluate_bind ..).trans (DeterministicAlgorithm.evaluate_bind ..))

variable {A test P} {E : ∀ F, Commitment → Trace → Option (P F).Weights} {E' : ∀ F, Commitment → Trace → Option (P F).Safeguard}
theorem rare_of {ε} {told : A → List Commitment} (source : VerdictsSoundAdaptiveAtEach (bitCheck A test P) anyPrompts (fun C Q => some (E · C Q))
    (fun a Q => some (told a, (E' · · Q))) (Reads P) ε) :
    RareMany (fun h (c : Commitment × A) => replyAt test P h c.1) (fun h c Q m => ¬ RightReply P E E' c.1 (told c.2) Q m (replyAt test P h c.1 m)) ε := by
  refine (src_verdictsAdaptive_iff_rare.1 source).mono (fun m => (promptCode m.2.1, m.2.1.output, .inl ⟨m.1, m.2.2.1⟩, [m.2.2.2.opening]))
    (fun m r => (marked r.1, decide ((r.2 m.2.2.2.slot).bind (·.2.join) = some m.2.2.2.bits))) (fun h c m => ?_) fun h c Q m bad => ?_
  · simp only [anyPrompts_code, marked_map, check_at]
    erw [read_at A test P h c ⟨m.1, m.2.2.1⟩]; unfold replyAt; dsimp only
    cases (test m.1).evaluate h
    · exact Prod.ext (by simp) rfl
    · rfl
  refine by_contra fun no => bad fun x yes => ?_
  unfold replyAt at yes ⊢
  cases t : (test m.1).evaluate h <;> rw [t] at yes; · cases yes
  obtain ⟨mem, yes⟩ := List.mem_filter.1 yes
  obtain ⟨_, ⟨⟩, _, ⟨⟩, w, a, v, rest⟩ := not_not.1 fun z => no ⟨x, by rwa [anyPrompts_code], (check_at ..).trans (Bool.and_eq_true_iff.2 ⟨t, yes⟩), _, congrFun (read_at ..) _, z⟩
  refine ⟨w, a, v, fun n => (rest _ rfl n).imp fun g => And.imp_right fun k passes slot => k _ ((if_pos t).trans ?_)⟩
  have := of_decide_eq_true passes
  rwa [slot, slotNumber, number_eq_old] at this
end

theorem errorWithSafeguards_eq (l) : errorWithSafeguards l = KL.Final.OnRequests.errorForBrought (l - 1) := by
  funext n k
  simp only [errorWithSafeguards, error_eq, KL.Final.OnRequests.errorForBrought, FlashProve.Compiler.collisionError, Nat.mul_comm k]

open KL.Final.Once KL.Bridge in
theorem sound_of_source {E} (finds : ∀ F C Q, ∀ v ∈ (picked F).weights C Q, weightsOf F v ∈ E F C Q) :
    SoundUnderLists PickedVerifierDescription.validateDigests (·.iop) E extractors.safeguard errorWithSafeguards := fun X told l few => by
  let A := bitCheck X PickedVerifierDescription.validateDigests PickedVerifierDescription.iop
  let sent (π : A.Shared) : bitCheckOfAnyFiles.ClientFiles := ⟨brought π.1, proofOf π.1 π.2⟩
  let i (π : A.Shared) := Brought.who (sent π)
  let M := Brought.member Brought.chair Brought.program
  have all := (Brought.roster (P := Brought.program) Brought.placed rfl).besideUntold (J := Empty) (fun j => j.elim) KL.Final.Proof.rare anyPrompts_length (Brought.brief (P := Brought.program) Brought.placed rfl) (fields := 43)
    Brought.narrowed (tie ·.1.1.1.1) (fun q => Brought.tie_few _) Brought.opensAt (t := l - 1 - 6)
    (F := A.Shared) told (fun a => (few a).trans (by omega)) (fun c π => (c.1, π.2.2.2.safeguardCommitment)) (fun _ _ => .head _) (X := Empty) (fun _ x => x.elim) i (fun π => ProofStrings.src π.2.2.2) Prod.mk (fun x => x.elim)
    (shared := A.shared) (slot := A.slot)
    (check := fun c x y π => do pure ((← tie (picked (A.shared π).1)) && (← ((M (i (A.shared π))).client c.1 x y (ProofStrings.src (A.shared π).2.2.2)).run).isSome))
    (read := fun c π e => do
      let passed ← tie (picked π.1)
      let reading ← ((M (i π)).opened (c.1, π.2.2.2.safeguardCommitment) (ProofStrings.src π.2.2.2) e).run
      pure fun slot => some (π, some (if passed then reading.bind (·.lookup slot) else none)))
    (e := fun C Q => some (E · C Q)) (e' := fun a Q => some (told a, (extractors.safeguard · · Q))) (IsRight := Reads PickedVerifierDescription.iop) (fun _ => rfl)
    (fun _ _ _ _ _ => by simp only [Src.evaluate_bind, Src.evaluate_pure]; rfl)
    (fun h c π e slot => by simp only [Src.evaluate_bind, Src.evaluate_pure]; erw [if_pos rfl]; rfl) (fun _ _ x => x.elim)
    (fun c Q π x y r w found ⟨known, claim⟩ rest => ⟨_, rfl, _, rfl, by
      have own := (arrayOf_weightsOf π.1 w).symm
      have valid := (validOutput_iff π.1 own x y).2 ((Brought.extracted (i π) (c := default) (log := [])).2.2 claim)
      refine ⟨_, finds π.1 _ _ w ((Brought.found (x := picked π.1)).1 known ((Brought.extracted (i π)).1 found)), valid, fun u mem named => ?_⟩
      obtain ⟨known, g, found, right⟩ := rest u mem named
      obtain ⟨g, rfl⟩ := (safeguardEquiv π.1).surjective g
      exact ⟨g, (mem_safeguard _).2 ((Brought.found (x := picked π.1)).2 known ((Brought.extracted (i π)).2.1 found)), fun v m =>
        (isVerdict_iff _ π.2.1 own g valid.1 v).1 ((KL.Final.Proof.right_iff ..).1 (right v m))⟩⟩) fun _ x => x.elim
  simp only [Fintype.card_empty, zero_add, Nat.cast_one, one_mul] at all
  rw [errorWithSafeguards_eq]
  refine rare_of ((KL.Final.Proof.offRule (A := A) all fun h k => ⟨?_, fun c π e => ?_⟩).fromOne fun q n _ => KL.Final.OnRequests.Proof.summedBrought (by norm_num))
  · rintro c x y (π | ⟨⟨⟩⟩)
    refine (check_at ..).trans (.trans ?_ (.symm ((Src.evaluate_bind ..).trans (Src.evaluate_bind ..))))
    rw [validateDigests_eq]
    change _ = ((tie (picked π.1)).evaluate h && _)
    cases t : (tie (picked π.1)).evaluate h; · rfl
    rw [HolographicProtocol.verify, evaluate_workRuled, show ruledHash h = h from k]
    exact ((outers π.1 π.2.1).check_eq h c.1 x y π.2.2.1 π.2.2.2).trans (congrArg Option.isSome ((Brought.checkedAt (sent π) t).1 ..).symm)
  refine (read_at ..).trans (.trans (funext fun slot => ?_) (.symm ((Src.evaluate_bind ..).trans (Src.evaluate_bind ..))))
  refine congrArg (fun r => some (π, some r)) ?_
  rw [validateDigests_eq]
  cases t : (tie (picked π.1)).evaluate h; · rfl
  have a := (outers π.1 π.2.1).evidence_eq h (c.1, π.2.2.2.safeguardCommitment) π.2.2.1 π.2.2.2 e [] false
  rw [show ruledHash h = h from k] at a
  exact (congrFun a slot).trans (congrArg (Option.bind · (List.lookup slot)) ((Brought.checkedAt (sent π) t).2.2 _ _).symm)

theorem picked_sound : SoundUnderLists PickedVerifierDescription.validateDigests (·.iop) extractors.weights extractors.safeguard errorWithSafeguards :=
  sound_of_source fun F _ _ _ => mem_of_source F

theorem strict_sound : SoundUnderLists PickedVerifierDescription.validateDigests (·.iop) strict.weights extractors.safeguard errorWithSafeguards :=
  sound_of_source fun F _ _ v m => (mem_strict F).2 ⟨v, m, rfl⟩

end Proofs.Picked
