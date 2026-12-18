-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Code.Boxes
import Statements.Surface.Compare
import Statements.Surface.Refined
import Proofs.Bridge.Compare

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Published protocols are zero-knowledge commit-and-prove arguments in the older notion.** Take a published protocol ("The published protocols" of STATEMENTS.html) with IOP $\Pi$. There are extractors $\mathcal E$ and $\mathcal E'$, which map a commitment and a trace to weights of $\Pi$ or $\bot$ and to a safeguard of $\Pi$ or $\bot$, as follows. The commitment to weights (`HolographicIOP.commit`) binds the committer to the weights themselves with $\mathcal E$, and that to safeguards binds it to the safeguards with $\mathcal E'$ (`BindsToValues`), both with the binding error (`bindingError`).
For a verifier key $(C, C')$ of two commitments and a trace $\mathsf{tr}$ (`Trace`), the extracted index is $(\mathcal E(C, \mathsf{tr}), \mathcal E'(C', \mathsf{tr}))$, or $\bot$ if one part is. The extracted witness is trivial.
There is one simulator $\mathcal S$ (`IndexSimulator`) such that, for any specified provers (`ExplicitProtocol`), their argument (`HolographicIOP.Provers.commitAndProve`), with validity (`ExplicitProtocol.IsValid`) as its condition, is a zero-knowledge commit-and-prove argument (`IsCommitAndProve`) with this extractor and $\mathcal S$. Let $N$ be the number of batches in the proof bound (`ProofBound`) of the protocol claim (`ProtocolName`). The errors are, in order, $0$, the knowledge error for one proof (`knowledgeError`) and the zero-knowledge error for single requests for the bound $N$ (`singleRequestError`). -/
theorem publishedArgumentsMeetOlderNotion
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    ∃ E E', BindsToValues (P.iop.commit P.iop.weights) id E bindingError ∧
      BindsToValues (P.iop.commit P.iop.safeguard) id E' bindingError ∧
    let index : Commitment × Commitment → Trace → Option P.iop.Secrets
      | (C, C'), tr => do pure (← E C tr, ← E' C' tr)
    ∃ simulator, ∀ H ∈ P.provers,
      IsCommitAndProve (H.commitAndProve P.IsValid)
        { index, witness _ _ _ _ _ := () } simulator 0 knowledgeError
        (singleRequestError name.claim.bound.batches) := by
  with_reducible_and_instances exact @Bridge.publishedArgumentsMeetOlderNotion files name

/-! **Exact scores have guarantees in the first version's definitions.** Take a published protocol ("The published protocols" of STATEMENTS.html) with IOP $\Pi$ and model class $s$. There is a map $\operatorname{next}$ to next tokens, and for all specified provers (`ExplicitProtocol`) a map $\operatorname{lay}$ to batch layouts, both as in `HolographicIOP.Provers.firstVersion`, such that the following holds. Let $\mathsf{sc}$ be a score number (`KL.Eval.Score.number`) with $7 \mid \mathsf{sc}$, the score of a request to prove that is valid for some secrets (`ExplicitProtocol.IsValid`). Let $\mathsf{Sys}$ be the argument system for these provers and maps, validity as its condition, $\mathsf{sc}$ and any safeguard $g$. A proof is _empty_ if it is the empty proof at some batch layout (`HolographicIOP.noProof`).
Take a prompt $x$ and an output $y$. Let $(x, y)$ be well formed for $\Pi$ (`HolographicIOP`), and take an underlying request of the request to prove $(x, y, \mathsf{sc}, 0)$, whose safeguard bits are $0$ (`ProofRequest`, `ProofRequest.Carries`), with prompt $x'$, output $y'$, seed $\kappa$ and temperature $\tau$. Let $w$ be weights, $R$ the evaluation under $s$ of the model of $w$ (`KL.Eval.eval`), $\mathsf{next}_{\mathsf{Sys}}$ the next token of $\mathsf{Sys}$ and $\mathsf{samp}_R$ the sampled token (`sampledToken`). For $j < |y|$, with $y_{<j}$, $y'_{<j}$ the first $j$ tokens of $y$, $y'$,
$$\mathsf{next}_{\mathsf{Sys}}(w,\ x \,\|\, y_{<j}) = \mathsf{samp}_R(\kappa, \tau,\ x' \,\|\, y'_{<j}).$$
- $\mathsf{Sys}$ is sound (`FlashProve0160.Sound`) with the first version's soundness error (`FlashProve0160.finalSoundnessError`).
- $\mathsf{Sys}$ is sound and binds the committer to the weights (`FlashProve0160.SoundAndBinding`) with the first version's error for binding to the weights (`FlashProve0160.finalBindingError`), and, for the knowledge error for one proof $\varepsilon$ (`knowledgeError`), also with the error $t \mapsto \varepsilon(t, 0)$.
- Its verifier rejects empty proofs at every hash function.
A pair $(x, y)$ of a prompt and an output is _in scope_ if it is well formed for $\Pi$, and $(x, y, \mathsf{sc}, 0)$ has an underlying request that each decoding rule in a constraint block of $s$ permits (`KL.Eval.Scored.Permits`). It is _model-generated_ under weights $w$, written $(x, y) \in G_w$, if it is in scope and $y$ is the model's output (`FlashProve0160.ArgumentSystem.IsModelOutput`).
- $\mathsf{Sys}$ is complete on pairs in scope with error $0$ (`FlashProve0160.CompleteOn`).
- $\mathsf{Sys}$ hands out only empty proofs under weights $w$ at $(x, y) \notin G_w$ (`FlashProve0160.HandsOutNoProof`).
- Its honest parties stay within $2^{56}$ queries (`FlashProve0160.AtEveryRequest.WithinBudget`).
Let $N$ be the number of batches in the proof bound of the protocol claim (`ProtocolName`, `ProofBound`), and $\zeta$ the zero-knowledge error for single requests for the bound $N$ (`singleRequestError`). The _safeguard number_ of $(x, y)$ under $w$, with $\min \emptyset = 0$, is
$$b_w(x, y) = \min \{n \in \mathbb N : (x, y, \mathsf{sc}, n) \text{ is valid for } (w, g)\}.$$

- $\mathsf{Sys}$ has zero knowledge at every request with error $\zeta$ (`FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere`). Under weights $w$, the simulator is told $b_w(x, y)$ if $(x, y) \in G_w$, and otherwise $\bot$.
- If, for all weights $w$, $w'$, we have $b_w(x, y) = b_{w'}(x, y)$ whenever $(x, y) \in G_w \cap G_{w'}$, then $\mathsf{Sys}$ has zero knowledge on pairs in scope with error $\zeta$ (`FlashProve0160.ZeroKnowledgeOn`). -/
theorem publishedExactScoresMeetFirstNotion
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    let s := P.spec
    ∃ nextToken, ∀ H ∈ P.provers, ∃ layout,
    ∀ score, 7 ∣ score → (∃ x r, P.IsValid x r ∧ r.score = score) → ∀ g,
    let S := H.firstVersion P.IsValid nextToken layout score g
    let IsEmpty π := ∃ p, π = P.iop.noProof p
    (∀ w x y, P.iop.WellFormed x y → ∀ r,
      ProofRequest.Carries ⟨x, y, score, 0⟩ r → ∀ j < y.length,
      S.nextToken w (x ++ y.take j) =
        some (sampledToken (KL.Eval.eval s (P.model w)) r.seed r.temperature
          (r.prompt ++ r.reply.take j))) ∧
    (let ε t := knowledgeError t 0
    FlashProve0160.Sound S FlashProve0160.finalSoundnessError ∧
      FlashProve0160.SoundAndBinding S FlashProve0160.finalBindingError ∧
      FlashProve0160.SoundAndBinding S ε ∧
      ∀ hash C x y π, IsEmpty π →
        (S.verify C x y π).toRandomized.run hash = PMF.pure false) ∧
    let InScope (_ : P.iop.Weights) x y := P.iop.WellFormed x y ∧
      ∃ r, ProofRequest.Carries ⟨x, y, score, 0⟩ r ∧
        ∀ B ∈ s.blocks, ∀ label (D : KL.Eval.Scored),
          (label, D.written) ∈ B.items → D.Permits r
    let Generated w x y := InScope w x y ∧ S.IsModelOutput w x y
    let Refused w : List Token × List Token → Prop
      | (x, y) => ¬ Generated w x y
    FlashProve0160.CompleteOn S InScope 0 ∧
    FlashProve0160.HandsOutNoProof S Refused IsEmpty ∧
    FlashProve0160.AtEveryRequest.WithinBudget S (2 ^ 56) ∧
    let ζ := singleRequestError name.claim.bound.batches
    let bits w x y := sInf {n | P.IsValid (w, g) ⟨x, y, score, n⟩}
    let Any (_ : List Token × List Token) := True
    let told w : List Token × List Token → Option ℕ
      | (x, y) => if Generated w x y then some (bits w x y) else none
    FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S Any told ζ ∧
    ((∀ w w' x y, Generated w x y → Generated w' x y →
        bits w x y = bits w' x y) →
      FlashProve0160.ZeroKnowledgeOn S InScope ζ) := by
  with_reducible_and_instances exact @Bridge.publishedExactScoresMeetFirstNotion files name

end Statements.Surface
