-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/IopKeepsOnce.lean: **on a family of interactive oracle proofs: verdicts of many answers, each unlike file charged once.** The counted statements of CompilerChargesVerdictsOnce at the family in its layout (laidOutForAllModes). No protocol is named.
-/
import FaceProof.LinkedProtocolComplete
import FaceProof.LinkQueries
import Face.Shares
import FaceProof.OneTheoremBinding
import FaceProof.OneTheoremPrivacy
import Quick.Wd
import Plain.Quick.QLib_c
import QuickProof.RunHash
import Face.Final.IopChargesOnce
import Face.Final.CompilerChargesVerdictsOnce

/-!
LIMITS, first. Not claimed. The premises are met only at a small example without errors, not at FlashProve's proof system.
- **A cheat picks the counts**: the clients read whole whatever one-time files come without a digest, and at a call all of them. Upper bounds, not attacks. No program is tied to these clients.
- The limits of CompilerChargesVerdictsOnce hold, and those of IopChargesOnce but for the ones on kept digests and verdicts. Clients and bit checks are those of Family.modes; nothing here ties them to the compiled service or its bit check, and the clients take the files themselves, not the family's type of proofs. A yes at a call claims that weights are extracted, so where a call can be made the offline proof must find them at its own errors (finds), which round-by-round soundness does not give. The parts in which a call claims nothing and the verdicts against any provider are not typed for a family.
-/

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal Classical

namespace FlashProve.Iop
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict : Type} {family : Family T.Mode T.Weights Safeguard Verdict} {layout : FamilyLayout T.Mode family.Name T.Proof}
  {errors : FamilyErrors T.Mode} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields queries n : ℕ} {variants : List Token → List (List Token)}

/-- **Verdicts of many answers**, without links and with. -/
theorem compile_chargesVerdictsOnce {textOnly} {IsRight : T.Mode → T.Weights → Safeguard → List Token → List Token → Verdict → Prop} {slots : ℕ} (guarded : family.safeguard.isSome)
    (sound : family.RoundByRound (fun mode => (family.at mode).verdictGoal textOnly (IsRight mode)) errors) (regular : family.Regular layout errors round string charge fields)
    (small : (∀ mode, (family.batch mode).slots ≤ slots) ∧ slots ≤ 2 ^ 32) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    let modes := family.modes layout
    let Right weights safeguard prompt output (reading : T.Mode × Verdict) := IsRight reading.1 weights safeguard prompt output reading.2
    let error := chargedOnceError round string charge fields (queries + n * 35 + slots * 34)
    ((∀ mode commitments shared, ((compileBitCheck (modes.at mode) textOnly).read commitments shared []).asExperimentStep.QueryBound queries) →
      VerdictsSoundByKinds (modes.bitCheck textOnly) variants (family.extractor layout) (family.safeguardExtractor layout) Right (fun kind files => modes.bitChecked kind (files.1, files.2, none, none)) error) ∧
    ((∀ mode commitments shared, ((compileBitCheckLinked (modes.linked mode) textOnly).read commitments shared []).asExperimentStep.QueryBound queries) →
      VerdictsSoundByKinds (modes.bitCheckLinked textOnly) variants (family.extractor layout) (family.safeguardExtractor layout) Right modes.bitChecked error) := by
  obtain ⟨scheme, mem⟩ := Option.isSome_iff_exists.1 guarded
  have part : (scheme.dress layout.safeguard).salted ∈ (family.modes layout).safeguard := by show Option.map _ (Option.map _ family.safeguard) = _; rw [mem]; rfl
  have other : family.offline.extractSafeguard = scheme.extract := funext fun sampled =>
    congrArg (fun found : Option (Scheme family.Name Safeguard) => found.bind (·.extract sampled)) mem
  rw [Proof.Family.safeguardExtractor_eq layout mem, ← other]
  exact ⟨fun few => Final.compilerChargesVerdictsOnce (Proof.Once.laidOutModes_regular sound regular) small fewVariants few _ part,
    fun few => Final.compilerChargesVerdictsOnceWithLinks (Proof.Once.laidOutModes_regular sound regular) small fewVariants few _ part⟩

end FlashProve.Iop
