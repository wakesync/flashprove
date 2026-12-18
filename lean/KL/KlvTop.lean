-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvTop.lean: for all texts, the system whose verifier is the program is sound. -/
import KL.KlvOk
import KL.KindTop
namespace KL.Klv
open KL.File KL.Hash HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal NNRat

variable (T : Papers) (safe : Bool) (round total : ℚ≥0) (proofs : Run.Proofs) (rest : Unit → Bool)
/-- The checks ahead of all proofs: the kernel's yes and count, the distance of the check matrices, and a check that gives the function's debts. -/
def ahead : Option Ready := let kinds := T.kinds; let certs := T.certs; let a := Task.spawn fun _ => kinds.certified proofs certs; let b := Task.spawn rest
  told "the function" ((told "check matrices" ((ready T safe round total).filter fun _ => a.get)).filter fun _ => b.get)
/-- **The program**: an answer for each client, and the verdicts. -/
def program (log : Bool) (c c' : Commitment) (f : Shared) (all : List Client) (evidence : List ByteArray) : List Bool × Option (List (ℕ × ℕ)) :=
  let S := T.light; let found := (ahead T safe round total proofs rest).bind fun R => checked S safe log true R c c' f
  (clients S true found all, readings S true found evidence)

/-- The verifier says no unless the checks ahead pass. -/
@[reducible] def gate (ok : Bool) (A : ArgumentSystem) : ArgumentSystem := { A with verify c prompt output f := if ok then A.verify c prompt output f else pure false }
@[reducible] def gateBitCheck (ok : Bool) (A : BitCheck) : BitCheck :=
  { A with check c prompt output f := if ok then A.check c prompt output f else pure false, read c s e := if ok then A.read c s e else pure fun _ => none }
theorem gate_sound {ok A e claim ε} (h : ok = true → SoundForWith A e claim ε) : SoundForWith (gate ok A) e claim ε := by
  cases ok; swap; exact h rfl
  refine fun _ _ _ _ _ _ _ => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun h => ?_)) (MeasureTheory.lintegral_zero.trans_le bot_le)
  simp [bind, through_run_bind, through_run_step, eventProbability, pure, RandomizedOracleAlgorithm.run, DeterministicOracleAlgorithm.evaluate, PMF.toOuterMeasure_pure_apply]
theorem gate_verdicts {W S : Type} {ok A} {e : _ → _ → Option W} {e' : _ → _ → Option S} {right ε} (h : ok = true → VerdictsSound A e e' right ε) : VerdictsSound (gateBitCheck ok A) e e' right ε := by
  cases ok; swap; exact h rfl
  refine fun _ _ _ _ _ _ _ => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun h => ?_)) (MeasureTheory.lintegral_zero.trans_le bot_le)
  simp [bind, through_run_bind, through_run_step, eventProbability, pure, RandomizedOracleAlgorithm.run, DeterministicOracleAlgorithm.evaluate, PMF.toOuterMeasure_pure_apply]
theorem check_eq {W S V : Type} (P : Protocol W S V) (h c c' prompt output g) (e : (P.files g).safeguardCommitment = c') :
    (((compileBitCheck P false).trying ([·])).check (c, c') prompt output g).evaluate h = (P.verify c prompt output g).evaluate h := by
  refine (evaluate_bind ..).trans ?_
  simp only [compileBitCheck, Protocol.verify, e, evaluate_bind, evaluate_pure, and_true, Bool.decide_eq_true]
  cases Option.isSome _ <;> rfl
theorem read_eq {W S V : Type} (P : Protocol W S V) (h cs g evidence) :
    ((compileBitCheck P false).read cs g evidence).evaluate h = fun slot => (Check.at h (P.bitCheck cs g evidence)).bind (·.lookup slot) := evaluate_bind ..
end KL.Klv
