-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedFacts.lean: what the proofs on KL/KeyedSystem take from a line-up. -/
import KL.KeyedSystem
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open scoped ENNReal Classical
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop}
variable (modes part) in
/-- The safeguard's part is this one, and any files are a proof. -/
structure Plain where
  has : modes.safeguard = some part
  asProof : ProofFiles → modes.Proof
  reads : ∀ mode files, (modes.batch mode).files (asProof files) = files
/-- The start of the service is the two releases on one draw. -/
def Starts {A B : Type} (provider : Provider Mode Weights Safeguard A B) : Prop := ∀ weights safeguard hash,
  ((provider.service weights safeguard).start.run hash).map (fun (commitment, files, state) => let one := files.headD CodeToy.Argument.noFiles
    ((commitment, one.weights), (one.safeguardCommitment, one.safeguardWeights), state)) =
  (provider.sample.run hash).map fun randomness => ((provider.releaseModel weights randomness).evaluate hash, (provider.releaseSafeguard weights safeguard randomness).evaluate hash, provider.begin weights safeguard randomness)
variable (provider) in
/-- The provider's coins open its commitments. -/
def Opens : Prop := ∀ weights safeguard randomness hash,
  ((provider.releaseModel weights randomness).evaluate hash).1 = (modes.model.commit modes.randomString weights (provider.modelCoins weights randomness)).evaluate hash ∧
  ((provider.releaseSafeguard weights safeguard randomness).evaluate hash).1 = (part.commit modes.randomString safeguard (provider.safeguardCoins weights safeguard randomness)).evaluate hash
/-- The first request of a batch lies in the first slot. -/
def FirstSlot {A B : Type} (provider : Provider Mode Weights Safeguard A B) : Prop := ∀ weights safeguard state mode requests hash,
  ∀ made ∈ (((provider.service weights safeguard).batch state mode requests).run hash).support, (made.2.1 0).1 = 0
/-- The service with its budget, under the rule. -/
abbrev running {A B : Type} (provider : Provider Mode Weights Safeguard A B) (budget : LinkBudget) (weights : Weights) (safeguard : Safeguard) := ((provider.service weights safeguard).within budget).underRule endRule
abbrev limits (admits : Mode → List ClientRequest → Prop) (turns : ℕ) : Limits (Option Mode) := Limits.withLinks ⟨admits, turns, 2 ^ 64, 2 ^ 64⟩
variable (key Valid) in
/-- The service admits each valid request that a key takes. -/
def Takes (Admits admits : Mode → List ClientRequest → Prop) (weights : Weights) : Prop :=
  ∀ name (request : Request), Valid (key name).1 weights ((key name).2 :: request.words) request.reply → Admits (key name).1 [alone (key name).2 request] → admits (key name).1 [alone (key name).2 request]
variable (modes part Valid IsVerdict) in
/-- KL.ServesLinked in the terms of the modes; the hash function is that behind the rule. -/
def Serves (budget : LinkBudget) (weights : Weights) (safeguard : Safeguard) (hash : Hash) (view : ServiceView ((face Mode).withLinks (List ProofFiles))) : Prop :=
  ∃ setup ∈ view.published.head?, let c := view.commitment; let c' := setup.safeguardCommitment; let held := besideSetup (setup.weights, setup.safeguardWeights)
    ((∃ r, c = (modes.model.commit modes.randomString weights r).evaluate hash) ∧ ∃ r, c' = (part.commit modes.randomString safeguard r).evaluate hash) ∧ view.ServedWithin budget ∧
    (∀ turn mode file packages, view.batches[turn]? = some (some mode, some (.inl file), packages) → OnFiles ((view.linkBefore turn).getD view.published) file.1) ∧
    (∀ link ∈ view.links, ∀ one ∈ link.head?, one.weights.head? = some 1 ∧ one.safeguardWeights.head? = some 1) ∧
    ∀ i mode file packages, view.withoutLinks.batches[i]? = some (mode, file, packages) → let P := modes.at mode; let links := (modes.linked mode).links; let shared := file.1
      ∃ evidence reports, (∀ answer, (i, (), answer) ∈ view.withoutLinks.parts → answer = some (shared, evidence, reports)) ∧ shared.client = [] ∧ shared.safeguardCommitment = c' ∧ ∃ verdicts : ℕ → ℕ,
        Check.at hash (P.bitCheckLinked links (c, c') (held shared).1 (held shared).2 evidence (none, none) (none, none)) = some ((List.range P.slots).map fun i => (i, verdicts i)) ∧
        ∀ request slot own, (request, slot, own) ∈ packages → Valid mode weights request.prompt request.output →
          slot < P.slots ∧ IsVerdict mode weights safeguard request.prompt request.output (verdicts slot) ∧ ∃ client ∈ own, number ((client.drop 1).take 4) = slot ∧ let files := held { shared with client }
            Check.at hash (P.checkLinked links false c request.prompt request.output files.1 files.2 (none, none) (none, none)) = some ()
end KL.Keyed
