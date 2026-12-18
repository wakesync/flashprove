-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Code.PublishedBoxes
import Proofs.Earlier.Page.PublishedGamesTwinsCompare
import Proofs.Family.PublishedGamesTwinsCompare
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Published protocols are zero-knowledge commit-and-prove arguments in the older notion.** Let $P$ be a published protocol ("The published protocols" of STATEMENTS.html) with IOP $\Pi$. There are extractors $\mathcal E$ and $\mathcal E'$ for the secrets of $\Pi$ as follows. The commitment to weights is binding to the weights themselves with $\mathcal E$, and that to safeguards is binding to the safeguards with $\mathcal E'$ (`BindingToValues`), both with the binding error (`bindingError`).
For a verifier key $(C, C')$ and a trace $\mathsf{tr}$, the extracted index is $(\mathcal E(C, \mathsf{tr}), \mathcal E'(C', \mathsf{tr}))$, or $\bot$ if one part is. The extracted witness is trivial.
There is one simulator $\mathcal S$ such that, for any specified provers (`ExplicitProtocol`) and valid requests (`ExplicitProtocol.IsValid`), their argument (`HolographicProtocol.commitAndProve`) is a zero-knowledge commit-and-prove argument (`IsCommitAndProve`) with this extractor and $\mathcal S$. The errors are $\alpha = 0$, the knowledge error for one proof (`knowledgeError`) and $\zeta_N$ (`singleRequestError`), for the number $N$ of batches in the proof bound (`ProtocolClaim`). -/
theorem publishedArgumentsMeetOlderNotion
    (files : AuxiliaryFiles) (name : Published) :
    let P := (publishedProtocols files).protocol name
    ∃ E E', BindingToValues P.iop.commit id E bindingError ∧
      BindingToValues P.iop.commitSafeguard id E' bindingError ∧
    let index : Commitment × Commitment → Trace → Option P.iop.Secrets
      | (C, C'), tr => do pure (← E C tr, ← E' C' tr)
    ∃ simulator, ∀ x ∈ P.provers,
      IsCommitAndProve (P.iop.commitAndProve P.IsValid x.provers)
        { index, witness _ _ _ _ _ := () } simulator 0 knowledgeError
        (singleRequestError name.claim.bound.batches) := by
  with_reducible_and_instances exact @Bridged.publishedArgumentsMeetOlderNotion files name

/-! **Exact scores have guarantees in the first version's definitions.** Let $P$ be a published protocol ("The published protocols" of STATEMENTS.html) with IOP $\Pi$ and model class $s$. Let $\mathsf{sc}$ be a score number (`KL.Eval.Score.number`) with $7 \mid \mathsf{sc}$ that some valid request has (`ExplicitProtocol.IsValid`). Let $\mathsf{Sys}$ be the argument system (`HolographicProtocol.firstVersion`) for $\mathsf{sc}$, a safeguard $g$ and specified provers (`ExplicitProtocol`). A proof is _empty_ if its index key, its proof-string tuple (`ProofStrings.empty`) and its opening are empty and its safeguard bits are $0$.
Let $(0 \| x, y)$ be well formed for $\Pi$, and $r$ an underlying request of the request to prove $(x, y, \mathsf{sc}, 0)$ (`ProofRequest`, `ProofRequest.Carries`) with prompt $x'$, output $y'$, seed $\kappa$ and temperature $\tau$. For all $w$ and $j < |y|$,
$$\mathsf{next}_{\mathsf{Sys}}(w,\ x \,\|\, y_{<j}) = \mathsf{samp}_R(\kappa, \tau,\ x' \,\|\, y'_{<j}),$$
where $\mathsf{next}_{\mathsf{Sys}}$ is the next token of $\mathsf{Sys}$, $\mathsf{samp}$ the sampled token (`sampledToken`) and $R$ the evaluation under $s$ of the model of $w$.
- $\mathsf{Sys}$ is sound (`FlashProve0160.Sound`) with the error `FlashProve0160.finalSoundnessError`.
- $\mathsf{Sys}$ is sound and binding (`FlashProve0160.SoundAndBinding`) with the error `FlashProve0160.finalBindingError`, and also with the error $t \mapsto \varepsilon(t, 0)$, for the knowledge error for one proof $\varepsilon$ (`knowledgeError`).
- Its verifier rejects empty proofs at every $H$.
A pair $(x, y)$ is _in scope_ if $(0 \| x, y)$ is well formed for $\Pi$, and $(x, y, \mathsf{sc}, 0)$ has an underlying request that each decoding rule in a constraint block of $s$ permits (`KL.Eval.Scored.Permits`). It is _model-generated_ under $w$, written $(x, y) \in G_w$, if it is in scope and $y$ is the model's output (`FlashProve0160.ArgumentSystem.IsModelOutput`).
- $\mathsf{Sys}$ is complete on pairs in scope with error $0$ (`FlashProve0160.CompleteOn`).
- $\mathsf{Sys}$ hands out only empty proofs at $(x, y) \notin G_w$ (`FlashProve0160.HandsOutNoProof`).
- Its honest parties stay within $2^{56}$ queries (`FlashProve0160.AtEveryRequest.WithinBudget`).
Let $\zeta = \zeta_N$ (`singleRequestError`), for the number $N$ of batches in the proof bound (`ProtocolClaim`). The _safeguard number_, with $\min \emptyset = 0$, is
$$b_w(x, y) = \min \{b \in \mathbb N : (x, y, \mathsf{sc}, b) \text{ is valid for } (w, g)\}.$$

- $\mathsf{Sys}$ has zero knowledge at every request with error $\zeta$ (`FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere`). The simulator is told $b_w(x, y)$ if $(x, y) \in G_w$, and otherwise $\bot$.
- If $b_w(x, y) = b_{w'}(x, y)$ whenever $(x, y) \in G_w \cap G_{w'}$, then $\mathsf{Sys}$ has zero knowledge on pairs in scope with error $\zeta$ (`FlashProve0160.ZeroKnowledgeOn`). -/
theorem publishedExactScoresMeetFirstNotion
    (files : AuxiliaryFiles) (name : Published) :
    let P := (publishedProtocols files).protocol name
    let s := name.claim.spec
    ∀ score, 7 ∣ score → (∃ x r, P.IsValid x r ∧ r.score = score) →
    ∀ g, ∀ provers ∈ P.provers,
    let S := P.iop.firstVersion P.IsValid provers.provers score g
    let IsEmpty {Layout}
        (π : (Layout × IndexKey × ProofStrings) × ℕ × Bytes) :=
      let ((_, sent), rest) := π
      sent = ({}, ProofStrings.empty) ∧ rest = (0, [])
    (∀ w x y, P.iop.WellFormed (0 :: x) y → ∀ r,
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
    let InScope (_ : P.iop.Weights) x y := P.iop.WellFormed (0 :: x) y ∧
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
  with_reducible_and_instances exact @Bridged.publishedExactScoresMeetFirstNotion files name

end Statements
