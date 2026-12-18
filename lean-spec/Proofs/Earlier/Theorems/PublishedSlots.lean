-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.BatchCompiler
import Statements.Code.PublishedBoxes
import Statements.Code.SlotsBoxes
import Proofs.Family.ClosedSlots
import Proofs.Family.PublishedSlots
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
open KL
open KL.Eval (Scored)

/-! **The IOP of a published protocol has fewer than 2^(2^133) values of the weights.** The weights of the IOP of a published protocol take finitely many values, fewer than $2^{2^{133}}$. -/
theorem publishedWeightsAreFew
    (files : AuxiliaryFiles) (name : Published) :
    let P := ((publishedProtocols files).protocol name).iop
    Finite P.Weights ∧ (Nat.card P.Weights).size ≤ 2 ^ 133 := by
  with_reducible_and_instances exact @Bridged.publishedWeightsAreFew files name

/-! **Non-vacuity: some record group passes the aggregate score test.** There are a record group of $30$ client records that passes the aggregate score test ("Client tools (Lean)" of STATEMENTS.html), a standard decoding rule (`IsStandard`) and a model behavior whose logits are all $0$, with the following property. Each client record has temperature $0$ and $64$ output tokens, and witnesses the met score with sum level $8$, outlier level $0$ and end bit $1$ (`ShowsMetScore`). -/
theorem someRecordGroupPasses :
    ∃ (group : KL.Final.Record) (D : Scored) (R : Eval.Run),
      verifierTools.aggregateScoreTest group ∧
      group.lines.length = 30 ∧
      IsStandard D ∧ (∀ text u, R.logits text u = 0) ∧
      ∀ r ∈ group.lines, r.temperature = 0 ∧ r.reply.length = 64 ∧
        ShowsMetScore D R r ⟨some 8, some 0, true⟩ := by
  with_reducible_and_instances exact @Bridged.someRecordGroupPasses

/-! **Verification splits into a check of prompt and output and a check of the safeguard bits.** Fix an IOP (`HolographicProtocol`) and a hash function. A request passes the full request check (`HolographicProtocol.checkAll`) if and only if the following conditions hold.

- The batch layout allows its score and temperature.
- The proof names the second commitment.
- The compiled verifier accepts score, prompt and output (`HolographicProtocol.verify`).
- The safeguard bits pass the check without prompt and output at the client's slot (`HolographicProtocol.checkWithoutMessages`).

In the last check, any string may replace the client string. -/
theorem verificationSplitsInTwoChecks (P : HolographicProtocol) (h : Hash)
    (C C' : Commitment) (r : ProofRequest) (p key)
    (strings : ProofStrings) (opening other : Bytes) :
    let x := r.score :: r.prompt
    (decides (P.checkAll C C' r (p, key, strings) opening)).evaluate h ↔
      P.Allows p x ∧ strings.safeguardCommitment = C' ∧
      (P.verify C x r.output (p, key, strings)).evaluate h ∧
      (decides (P.checkWithoutMessages C C'
        ⟨slotNumber strings.slotString, r.bits, opening⟩
        (p, key, { strings with slotString := other }))).evaluate h := by
  with_reducible_and_instances exact @Bridged.verificationSplitsInTwoChecks P h C C' r p key strings opening other

/-! **Delayed opening of slots needs no hash queries and has bounded activity.** Let $t \in \mathbb{N}$, and let the idle instances be those that aren't proving steps (`BatchInstruction`). Take a bound-enforcing batch prover for $t$ proving steps. Its slot-opening prover (`HolographicProtocol.slotOpeningProver`) has the activity bound $t$ (`StatefulProver.WorksAtMost`). -/
theorem slotOpeningNeedsNoQueries (P : HolographicProtocol)
    (IsValid H bound secrets) (t : ℕ) :
    (P.slotOpeningProver IsValid H bound secrets t).WorksAtMost
      (Set.range (.inl ∘ .inl))ᶜ t := by
  with_reducible_and_instances exact @Bridged.slotOpeningNeedsNoQueries P IsValid H bound secrets t

end Statements
