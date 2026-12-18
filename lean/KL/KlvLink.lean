-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvLink.lean: the program with links, and its soundness. -/
import KL.KlvTop
namespace KL.Klv
open KL.File KL.Hash HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal NNRat

variable (T : Papers) (round total : ℚ≥0) (proofs : Run.Proofs) (rest : Unit → Bool)
/-- **The program**, for a batch on copies that links tie to the commitments. -/
def programLinked (log : Bool) (c c' : Commitment) (f : Shared) (later : Option ByteArray × Option ByteArray) (all : List Client) (evidence : List ByteArray) : List Bool × Option (List (ℕ × ℕ)) :=
  let S := T.light; let found := (ahead T true round total proofs rest).bind fun R => checkedLinked S log true R c c' f later
  (clients S true found all, readings S true found evidence)
variable (M : Meaning) (U : ServiceTypes) (proof : U.Package → ProofFiles) {Secrets : Type} {Tape : Unit → Type}
  (provers : Iop.Provers (T := (T.guarded M).kinds U proof) (T.guarded M).bitChecked Secrets Tape) (draws nextToken claims)
  (other : OtherFiles (Iop.laidOut (T := (T.guarded M).kinds U proof) (T.guarded M).bitChecked (T.guarded M).laid provers draws) Tape) (provider : U.Provider)
theorem some_eq {α : Type} (h) (x : Check α) : (do pure (← x.run).isSome : DeterministicOracleAlgorithm Bool).evaluate h = (Check.at h x).isSome := evaluate_bind ..
theorem check_linked {W S V : Type} (P : LinkedProtocol W S V) (h c c' prompt output g) (e : (P.files g.1).safeguardCommitment = c') :
    (((compileBitCheckLinked P false).trying ([·])).check (c, c') prompt output g).evaluate h = (Check.at h (P.check false c prompt output g)).isSome := by
  refine (evaluate_bind ..).trans ?_
  simp only [compileBitCheckLinked, e, evaluate_bind, evaluate_pure, and_true, Bool.decide_eq_true, Check.at]
  cases Option.isSome _ <;> rfl
theorem read_linked {W S V : Type} (P : LinkedProtocol W S V) (h cs g evidence) :
    ((compileBitCheckLinked P false).read cs g evidence).evaluate h = fun slot => (Check.at h (P.bitCheckLinked P.links cs g.1 g.2 evidence)).bind (·.lookup slot) := evaluate_bind ..
end KL.Klv
