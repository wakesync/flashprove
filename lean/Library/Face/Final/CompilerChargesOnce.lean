-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/CompilerChargesOnce.lean: **the compiler, many proofs under one commitment, each unlike file charged once**: any protocol, a mode for each proof, links or none, every variant of a prompt, a prover that sees each decision. No protocol is named. The game and round-by-round soundness (Face/ChargedOnce) are our own form.
-/
import FaceProof.ChargedOnce.OneMode
import FaceProof.AdaptiveEachOne
import FaceProof.PostingTree
import FaceProof.NoiseGumbel

/-!
LIMITS, first. Not claimed.
- **The counts are bounds on the prover, on every path, and a cheat picks them.** The verifier takes whatever files come with a proof, so against any prover each count is the number of proofs, and only the model's sample is paid once. One-time files count once against any prover only for a client that holds them, which compares them whole with those that came with the commitment and still checks every proof whole; no program is tied to such a client. Upper bounds, not attacks.
- A one-time file or a link is its bytes: one changed byte makes another file. A batch file is its bytes with its mode, both files of names, the heads in use and the safeguard's commitment (Modes.file). Files of names count with their paths, which is finer than what the first input hashes. A file counts when it is handed at a prompt that names a mode, whatever the answer.
- One commitment to the model for the run; the safeguard's may change, and each unlike one pays a sample: samples are counted by commitment, not by chain. A yes claims the relation of the named mode under the model's weights, nothing of the safeguard or of verdicts. Only the full check of the reply: no text check, no bit check (CompilerChargesVerdictsOnce), nothing left out at a kept digest. At most 2^32 slots a mode.
- The random oracle model, classical adversaries; protocols, modes, naming and variants are fixed before the hash function is drawn. The verifier has no coins of its own. The premise is round-by-round soundness of the files' rounds, not of an interactive oracle proof (for that: IopChargesOnce). The bound is averaged over the public string, and q counts all queries of committer and prover, honest proving too. The errors credit proofs of work as the round-by-round errors do. The bound on queries (few) is a premise on the compiled check; the checks' queries count in the collision term, for every proof, also where files repeat. All variants of a prompt name its mode. With no proof sent the error is above 0.
- All modes share the good strings, the samples and what a copy fixes; two modes have not both label and configuration alike. The collision term grows with the number of places at which a slot's request may hold the digest of the reply, from six on; five or fewer give the term of one proof (collisionAsForOneProof).
- A verifier that rejects everything meets the conclusions, and proofs that always reject meet the premises.
-/

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal Classical

namespace FlashProve.Final
open Compiler
variable {Mode Weights Safeguard Verdict : Type} {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {charge : FileKind → ℝ≥0∞} {queries n : ℕ}
  {variants : List Token → List (List Token)}

section modes
variable {modes : Modes Mode Weights Safeguard Verdict} {claim : Mode → Weights → List Token → List Token → Prop} {round string : ℝ≥0∞} {fields : ℕ}
  {sound : modes.RoundByRound extract extract' (fun mode => (modes.at mode).replyGoal (claim mode)) round string charge} (regular : sound.Regular fields)
  (small : ∀ mode, (modes.batch mode).slots ≤ 2 ^ 32) {naming : ModeNaming Mode} (keeps : naming.Keeps variants n)
include regular small keeps

variable (few : ∀ mode commitment prompt output proof, ((modes.linked mode).check false commitment prompt output proof).run.asExperimentStep.QueryBound queries)
include few

/-- **With links**: each proof may bring a link for the model, the safeguard, both or none. -/
theorem compilerChargesOnceWithLinks (nextToken sample prove) :
    SoundAdaptiveByKinds (modes.compileLinked naming nextToken sample prove) (modes.model.extractor extract) (naming.claim claim) variants (modes.handed naming)
      (chargedOnceError round string charge fields (queries + n * 35)) :=
  Compiler.Proof.Once.linked regular small keeps few nextToken sample prove

end modes

/-! ## 4. One mode, at the premises of the statements on one proof -/

variable {claim : Weights → List Token → List Token → Prop} {error : Errors}

/-! ## 5. The error and the premises -/

/-- The error written out. -/
theorem chargedOnceError_eq (round string : ℝ≥0∞) (fields checkQueries q proofs : ℕ) (most : FileKind → ℕ) : chargedOnceError round string charge fields checkQueries q proofs most =
    q * round + (1 + most .sample) * charge .sample + most .offline * charge .offline + most .link * charge .link + most .safeguardOffline * charge .safeguardOffline +
      most .safeguardLink * charge .safeguardLink + most .online * charge .online + string + collisionErrorAt fields (q + proofs * checkQueries) := by
  rw [chargedOnceError, show (Finset.univ : Finset FileKind) = {.offline, .link, .sample, .safeguardOffline, .safeguardLink, .online} from rfl]
  simp
  ring

theorem collisionAsForOneProof {fields : ℕ} (few : fields ≤ 5) (queries : ℕ) : collisionErrorAt fields queries = Compiler.collisionError queries :=
  Compiler.Proof.Once.collisionAt_small few queries

end FlashProve.Final
