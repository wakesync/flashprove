-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRequestPolicy.lean: the served model and its judges in one game on requests. After KL/FinalPolicy. -/
import KL.FinalRequestAny
import KL.FinalOnceTextOwn
noncomputable section
namespace KL.Final.OnRequests
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference OnRequest
open Final.Once (Brings BringsJudge tie)
open scoped ENNReal Classical
variable (judges : ℕ)
/-- Each proof is of a request to the served model or to a judge, with its files, tags and seals; or a judge's commit proofs come alone, and read no request. -/
def verifierOfTheText : Verifier (ToldAhead judges) where
  Key := (verifierOfAnyFiles.Key ⊕ Fin judges × BringsJudge) ⊕ Fin judges × BringsJudge
  Proof := (verifierOfAnyFiles.Proof ⊕ Fin judges × Σ picked : BringsJudge, picked.1.requestVerifier.Proof) ⊕ (Fin judges × BringsJudge) × Guarded.Seals × ProofFiles × LinkFiles
  key := .map (.map verifierOfAnyFiles.key fun x => (x.1, x.2.1)) (·.1)
  verify told request
    | .inl (.inl proof) => verifierOfAnyFiles.verify (told.1, told.2.safeguard) request proof
    | .inl (.inr (j, proof)) => verifierWithJudge.verify (told.1, told.2.safeguard, told.2.judge j) request ⟨.inr proof.1, proof.2⟩
    | .inr ((j, picked), files) => picked.1.onceHold (told.2.judge j) files.1 files.2
variable {judges} (told : Commitment × ToldAhead judges) (log : QueryLog)
/-- True of the secrets that the queries up to the telling hold. -/
def HoldsOfEach (request : OnRequest.Request) : (verifierOfTheText judges).Key → Prop
  | .inl (.inl served) => HoldsUnder served.1 (·.weights told.1 log) (·.safeguard told.2.safeguard log) request
  | .inl (.inr (j, picked)) => ∃ w ∈ picked.1.weights (told.2.judge j).1 log, ∃ s ∈ picked.1.safeguard (told.2.judge j).2 log, picked.1.judge.Holds w s request
  | .inr (j, picked) => (picked.1.weights (told.2.judge j).1 log).isSome ∧ (picked.1.safeguard (told.2.judge j).2 log).isSome
variable (accepted : (verifierOfTheText judges).Key → OnRequest.Request → Prop)
/-- All that is accepted holds. -/
def PolicyHolds : Prop := ∀ key request, accepted key request → HoldsOfEach told log request key
namespace Proof
theorem gated {V : Verifier} {B : BitCheck} (F : OnRequest.Follows V B) {h c r π} {t a named : Prop} [Decidable t] [Decidable named] {R : Type} {wrap : Option (Option B.Reading) → R} (inj : Function.Injective wrap) (check : (B.check c r.prompt r.reply (F.files π).1).evaluate h = true ↔ a ∧ named) :
    t ∧ (V.verify c r π).evaluate h = true ↔ F.allows (V.key π) r.prompt ∧ (t ∧ a) ∧
      wrap (if named then some (if t then (B.read c (B.shared (F.files π).1) (F.files π).2).evaluate h (B.slot (F.files π).1) else none) else none) = wrap (some (some (F.want (V.key π) r.bits))) := by
  rw [F.same, check, inj.eq_iff]; by_cases x : t <;> by_cases y : named <;> simp [x, y]
attribute [local irreducible] PublicFiles.outer PickedJudge.outer in
def follows (judges) : OnRequest.Follows (verifierOfTheText judges) (Once.bitCheckOfOwnReports judges) where
  files | .inl (.inl π) => (.inl (.inl ⟨π.1, π.2.1⟩), [π.2.2]) | .inl (.inr (j, π)) => (.inl (.inr (j, ⟨π.1, π.2.1⟩)), [π.2.2]) | .inr x => (.inr x, [])
  allows | .inl (.inl k) => k.1.1.files.allows | .inl (.inr k) => k.2.1.judge.allows | .inr _ => fun _ => true
  want | .inl (.inl k), b => .inl (.inl ⟨k.1.1, some (some (k.2, b))⟩) | .inl (.inr k), b => .inl (.inr (k.1, k.2.1, some (some ((), b)))) | .inr k, _ => .inr (k.1, k.2.1)
  same h c r := by
    rintro ((⟨x, π, y⟩ | ⟨j, x, π, y⟩) | ⟨⟨j, x⟩, f⟩)
    · have k := gated x.1.files.follows (h := h) (c := (c.1, c.2.safeguard)) (r := r) (π := (π, y)) (t := (tie x.1).evaluate h = true) (a := (x.1.files.onceVerify c.1 r.prompt r.reply π).evaluate h = true) (named := π.2.2.1.safeguardCommitment = c.2.safeguard)
        (wrap := fun v => (.inl (.inl ⟨x.1, v⟩) : (Final.bitCheckOfTheText judges).Reading)) (by rintro _ _ ⟨⟩; rfl) (by
        rw [show (x.1.files.onceVerify c.1 r.prompt r.reply π).evaluate h = _ from (evaluate_underRule ..).trans (evaluate_bind ..)]
        exact (iff_of_eq (congrArg (· = true) ((evaluate_underRule ..).trans (evaluate_bind ..)))).trans decide_eq_true_iff)
      simp only [verifierOfTheText, Once.bitCheckOfOwnReports, Once.bitCheckOfTheText, Once.bitCheckOfSomeSlots, Once.bitCheckOfAnyFiles, evaluate_bind, evaluate_pure, Bool.and_eq_true, Sum.map_inl, Function.comp, Option.map_some, Option.some.injEq]
      exact k
    · have k := gated ((x.1.outer.follows fun _ => x.1.judge.allows).underRule endRule) (h := h) (c := c.2.judge j) (r := r) (π := (π, y)) (t := x.1.onceTie.evaluate h = true)
        (a := (x.1.onceBitCheck.check ((c.2.judge j).1, π.2.2.1.safeguardCommitment) r.prompt r.reply π).evaluate h = true) (named := π.2.2.1.safeguardCommitment = (c.2.judge j).2)
        (wrap := fun v => (.inl (.inr (j, x.1, v)) : (Final.bitCheckOfTheText judges).Reading)) (by rintro _ _ ⟨⟩; rfl) (by
        rw [show (x.1.onceBitCheck.check ((c.2.judge j).1, π.2.2.1.safeguardCommitment) r.prompt r.reply π).evaluate h = _ from (evaluate_underRule ..).trans (evaluate_bind ..)]
        exact (iff_of_eq (congrArg (· = true) ((evaluate_underRule ..).trans (evaluate_bind ..)))).trans (decide_eq_true_iff.trans (and_congr_left' (decide_eq_true_iff.trans (and_iff_left rfl)).symm)))
      simp only [verifierOfTheText, Once.bitCheckOfOwnReports, Once.bitCheckOfTheText, Once.bitCheckWithJudge, evaluate_bind, evaluate_pure, Bool.and_eq_true, Sum.map_inl, Sum.map_inr, Sum.elim_inr, Option.some.injEq]
      exact k
    all_goals exact ⟨fun k => ⟨rfl, k, rfl⟩, (·.2.1)⟩
variable {told accepted} {l : Answers (Once.bitCheckOfOwnReports judges)} (heard : (follows judges).Heard accepted l)
include heard
theorem unsealed {k r} (m : accepted k r) : (Once.unsealed l).Heard r.prompt r.reply ((follows judges).want k r.bits) :=
  let ⟨_, p, π, e, _, _, i, j, b⟩ := heard k r m; ⟨p, _, e, _, _, List.mem_map.2 ⟨_, i, rfl⟩, j, by rcases π with (_ | _) | ⟨⟨_, _⟩, _⟩ <;> exact b⟩
end Proof
variable (judges) in
/-- **All proofs in one game.** After all commitments are told, and after any queries, the provider brings proofs of the served model and of judges in any order, with any seals, and sees all decisions. -/
theorem soundnessOfThePolicy (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    (verifierOfTheText judges).Always variants PolicyHolds (Keyed.errorForTheText judges) := by
  refine (Proof.follows judges).always (Once.soundnessOfThePolicyWithOwnReports judges variants few) fun c log a l heard each k r m => ?_
  have t := each _ _ _ (Proof.unsealed heard m); have u := (heard k r m).1
  rcases k with (k | k) | k
  · obtain ⟨w, x, y, z⟩ := t; obtain ⟨s, i, z⟩ := z _ rfl; exact ⟨w, x, s, i, u, y, z _ rfl⟩
  · obtain ⟨w, x, z⟩ := t; obtain ⟨s, i, z⟩ := z _ rfl; exact ⟨w, x, s, i, u, z _ rfl⟩
  all_goals exact t
end KL.Final.OnRequests
