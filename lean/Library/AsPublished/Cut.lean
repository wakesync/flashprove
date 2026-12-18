-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
AsPublished/Cut.lean: declarations of FlashProve 0.16.0, each cut byte for byte with its docstring by a program from files
whose imports reach the whole release. The sums below aren't compared with the public repository. Only this head, the import, the namespace and the lines that name the sources are new. There the
declarations lie in several namespaces; here in one. The paths and pages that the docstrings name are those of that release. Sources:
* lean/Ladder.lean (sha256 c3b6765b2feb504787681c16c58f4521c28c599a4a502cfddd5a3c324b3dd3d3)
* lean/Ladder/Bits.lean (sha256 beb03140b42c2d92d7d9857ef560d3c4fbbe6d27c2f28edfd931af07180b5e0f)
* lean/Ladder/PackageBits.lean (sha256 538d071f609cc560f762029e02ae9d8bef6ad4d444114456b5acd544d56b6e6d)
* lean/Johnson/Face/FinalStatement.lean (sha256 1407411a57c7d87eb32f7f054f4542684b3bcd7bc4772e01c3538343bace6b4a)
* lean/AtFullSide/Face/ZeroKnowledgeNumber.lean (sha256 62ffd718f1ce11af30dded9230b14849c7d8b0f64a6975cc70a90999f4659d20)
* lean/IntegerModel/Window.lean (sha256 48c5bbffff4bcb7e3be512523c90b8e1126b5ad03cd261e367bdbc258d2ec097)
* lean/VerifiableInference/AtEveryRequestGuards.lean (sha256 bafab05ddb1bc933eea36de9442d5f75ad44cb96558c97a525cf2300ef547768)
-/
import AsPublished.AtEveryRequest

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open scoped ENNReal

namespace FlashProve0160
open AtEveryRequest

-- lean/Ladder.lean, lines 237 to 239
/-- The honest side may fail with at most this probability. It leaves room for an honest search for
proof of work that gives up after a bounded number of tries. -/
def completenessErrorBound : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ 40

-- lean/Ladder.lean, lines 241 to 247
/-- The most queries to the hash function that the honest side may make. `RepliesFit` asks it, by
`WithinBudget`, of one run of the sampler, one of the committer and one of the prover together: one
commitment and one request, no batch. `bindingErrorInQueries` has it for one run of the committer. Statements
of this file that are no lines of the final statement ask it of `commit` and of `D`'s own parser, at
files in scope. One query counts as one, whatever its length; a typed query of the compiler costs
one query for each digest of its answer. The number is a choice. -/
def honestBudget : ℕ := 2 ^ 48

-- lean/Ladder.lean, lines 249 to 250
/-- 2^64 queries: past it the zero-knowledge line bounds no verifier and `ceiling` no adversary. -/
def queryBudget : ℕ := 2 ^ 64

-- lean/Ladder/Bits.lean, lines 84 to 85
/-- The factor in `soundnessErrorInQueries`. -/
def errorFactorPerQuery : ℕ := 16

-- lean/Ladder/Bits.lean, lines 87 to 91
/-- What `soundnessErrorInQueries` adds to the adversary's and the parser's queries: the allowance for the verifier's
own (see `VerifierWithin` for what is counted, and in which unit). The number is a choice; apart
from `VerifierWithin` no statement says that it is enough. `finalSound`, a theorem, has it in its
error and takes no premise on it. In `bindingErrorInQueries`, where no verifier runs, it is slack. -/
def verifierQueryAllowance : ℕ := 2 ^ 23

-- lean/Ladder/Bits.lean, lines 93 to 98
/-- The soundness error, where t bounds the adversary's queries and n the
parser's: with T = t + n + `verifierQueryAllowance` it is `errorFactorPerQuery` · T / 2^128 + (T + 2)² / 2^256. That is 16
/ 2^128, or 124 bits, for each query, and about 2^-101 at t = n = 0. -/
def soundnessErrorInQueries (t n : ℕ) : ℝ≥0∞ :=
  ((errorFactorPerQuery * (t + n + verifierQueryAllowance) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
    (((t + n + verifierQueryAllowance + 2) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256

-- lean/Ladder/Bits.lean, lines 100 to 112
/-- The binding error, where t bounds the committer's and the opener's queries together:
`errorFactorPerQuery` · (t + `verifierQueryAllowance`) / 2^128 + (t + `honestBudget` + `verifierQueryAllowance` + 2)² / 2^256. That is
about 2^-101 at t = 0. The experiment of `SoundAndBinding`'s second clause runs the honest committer
once more, and these queries are not the adversary's; `honestBudget` stands for them in the square
term. The harm that such a run can do is that one of its answers equals another answer, or a value
that the adversary wrote. A bound by such events alone has the form 3 · (t + 2 q + 2)² / 2^256,
where q bounds one run of the committer. Wherever this error is below 1, that bound lies below it
thanks to the linear term, not to the square term: without the linear term the square term would
have to take that form. The linear term may also have to pay for events that a committer can search
for, such as a collision at a seed. -/
def bindingErrorInQueries (t : ℕ) : ℝ≥0∞ :=
  ((errorFactorPerQuery * (t + verifierQueryAllowance) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
    (((t + honestBudget + verifierQueryAllowance + 2) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 256

-- lean/Ladder/PackageBits.lean, lines 97 to 99
/-- The larger of the soundness error at 2^23 parser queries (`verifierQueryAllowance`, the bound on `D`'s own
parser) and the binding error `bindingErrorInQueries`. -/
def levelError (t : ℕ) : ℝ≥0∞ := max (soundnessErrorInQueries t verifierQueryAllowance) (bindingErrorInQueries t)

-- lean/Johnson/Face/FinalStatement.lean, lines 218 to 219
/-- The bound on completeness: 2 ^ -40. -/
abbrev finalCompletenessError : ℝ≥0∞ := completenessErrorBound

-- lean/Johnson/Face/FinalStatement.lean, lines 221 to 222
/-- The honest side's budget: 2 ^ 48 queries. -/
abbrev honestQueryBudget : ℕ := honestBudget

-- lean/Johnson/Face/FinalStatement.lean, lines 224 to 225
/-- The bound on soundness, for an adversary with queries queries to the hash function. -/
abbrev finalSoundnessError (queries : ℕ) : ℝ≥0∞ := soundnessErrorInQueries queries 1

-- lean/Johnson/Face/FinalStatement.lean, lines 227 to 228
/-- The bound on binding, for an adversary with queries queries to the hash function. -/
abbrev finalBindingError (queries : ℕ) : ℝ≥0∞ := levelError queries

-- lean/Johnson/Face/FinalStatement.lean, lines 230 to 231
/-- The verifier's queries up to which the bound on zero knowledge is asked. -/
abbrev finalVerifierQueries : ℕ := queryBudget

-- lean/Johnson/Face/FinalStatement.lean, lines 233 to 234
/-- The replies under one commitment up to which the bound on zero knowledge is asked. -/
abbrev finalReplyCount : ℕ := 688127

-- lean/AtFullSide/Face/ZeroKnowledgeNumber.lean, lines 28 to 29
/-- 2^-154. -/
def finalZeroKnowledgeError : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ 154

-- lean/IntegerModel/Window.lean, lines 10 to 14
/-- The 1,024 tokens of a request that is built with the empty list for the prover's padding
(`requestOfTokens`, VerifiableInference/RequestOfTokens.lean): the prompt, the output, then token 0
as often as needed. With 1,025 tokens in all, the last output token is outside it. -/
def zeroFilledWindow (prompt output : List Nat) : List Nat :=
  (prompt ++ output ++ List.replicate 1024 0).take 1024

-- lean/VerifiableInference/AtEveryRequestGuards.lean, lines 60 to 67
/-- At the requests that `unserved` names the system's prover hands out no proof: all that it can
return meets `isNoProof`. -/
def HandsOutNoProof (system : ArgumentSystem) (unserved : system.Weights → Request → Prop)
    (isNoProof : system.Proof → Prop) : Prop :=
  ∀ (weights : system.Weights) (randomness : system.CommitmentRandomness) (request : Request)
    (hash : Hash) (form : system.Proof),
    unserved weights request →
      (system.prove weights randomness request.1 request.2).run hash form ≠ 0 → isNoProof form

end FlashProve0160
