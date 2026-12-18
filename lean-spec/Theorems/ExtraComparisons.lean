-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Code.DescriptionBoxes
import Statements.Comparisons
import Statements.DecodingRules
import Proofs.Extra.Comparisons
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **FlashProve is a zero-knowledge commit-and-prove argument in the older notion.** Take separated parameters under their published separators (`SeparatedParameters.published`). There are extractors $\mathcal E$ and $\mathcal E'$ for the two secrets of the IOP such that the following holds. The commitment to the weights is binding with $\mathcal E$, and that to the safeguard with $\mathcal E'$ (`BindsWith`), both with the binding error for any verifier description (`bindingErrorForAnyProtocol`).
Let a prover description pass its validity check, and let $N$ be the number of batches in the proof bound (`ProofBound`), or $2^{15}$ if this is less. Then each pair of secrets $s$ has honest provers that the prover description specifies for $s$ alone (`KeyedIOP`). There is a simulator $\mathcal S$ for which the following is true at each choice of such provers $H_s$.
Their argument (`KeyedIOP.commitAndProve`) is a zero-knowledge commit-and-prove argument (`IsCommitAndProve`). Its extractor returns, as the index, the pair of what $\mathcal E$ and $\mathcal E'$ return. Its simulator is $\mathcal S$, and its errors are the following.

- $\alpha = 0$.
- $\varepsilon(n, n')$ is the soundness error for fixed verifier descriptions (`finalSoundnessError`) at $n + n'$.
- $\zeta(n, k)$ is the zero-knowledge error (`zeroKnowledgeErrorAt`) if $k \le N$, and otherwise $1$. -/
theorem flashProveIsCommitAndProve
    (pp : SeparatedParameters validityChecker.core translator.core) :
    let I := pp.published.translated
    let ε := bindingErrorForAnyProtocol
    ∃ E E',
      BindsWith I.iop.commit E ε ∧ BindsWith I.iop.commitSafeguard E' ε ∧
    ∀ description, ∀ bound ∈ validityChecker.core.checkProverDescription
        pp.description description,
      (∀ s, (I.provers description {s}).Nonempty) ∧
      ∃ simulator, ∀ H : I.iop.Secrets → HonestProvers I.iop,
      (∀ s, ∃ join, ⟨H s, join⟩ ∈ I.provers description {s}) →
      IsCommitAndProve (I.commitAndProve pp.onTensors H)
        ⟨fun (C, C') Q => do pure (← E C Q, ← E' C' Q),
          fun _ _ _ _ _ => ()⟩ simulator 0
        (finalSoundnessError <| · + ·)
        fun n k => if k ≤ min bound.batches (2 ^ 15)
          then zeroKnowledgeErrorAt n k else 1 := by
  with_reducible_and_instances exact @Proved.flashProveIsCommitAndProve _ pp

/-! **Exact scores have guarantees in the first version's definitions.** Take separated parameters under their published separators (`SeparatedParameters.published`), a score number (`KL.Eval.Score.number`) that is divisible by $7$ and permitted at temperature $0$, a safeguard $g$ and honest provers $H$. Let $S$ be their argument system (`KeyedIOP.firstVersion`). A proof is _empty_ if its index key, its proof-string tuple (`ProofStrings.empty`) and its opening are empty and its safeguard bits are $0$.
Take weights and a prompt with an output that is well formed for the IOP and has an underlying request (`ProofRequest.Carries`). Consider the model that is read off the weights (`SpecOnTensors.text`). Before each token of the output, the next token of $S$ is the one that this model samples (`sampledToken`) with the seed and temperature of the underlying request.
$S$ has the following properties.

- It is sound (`FlashProve0160.Sound`) with the error `FlashProve0160.finalSoundnessError`.
- It is sound and binding (`FlashProve0160.SoundAndBinding`) with the error `FlashProve0160.finalBindingError`, and also with the soundness error for fixed verifier descriptions (`finalSoundnessError`).
- Its verifier rejects empty proofs at every hash function.
Now let a prover description pass its validity check and specify $H$ for all secrets (`KeyedIOP`). A prompt with an output is _in scope_ if the model class permits it at this score number (`SpecOnTensors.MeetsScore`) and it is well formed for the IOP. It is _model-generated_ under weights if it is in scope and the output is the model's (`FlashProve0160.ArgumentSystem.IsModelOutput`).
Then $S$ has the following further properties.

- It is complete on requests in scope with error $0$ (`FlashProve0160.CompleteOn`).
- It hands out only empty proofs at requests that aren't model-generated (`FlashProve0160.HandsOutNoProof`).
- Its honest parties stay within $2^{56}$ hash queries (`FlashProve0160.AtEveryRequest.WithinBudget`).
Let $N$ be the number of batches in the proof bound (`ProofBound`), or $2^{15}$ if this is less. Let $\zeta(n, k)$ be the zero-knowledge error (`zeroKnowledgeErrorAt`) if $k \le N$, and otherwise $1$.

- $S$ has zero knowledge at every request with error $\zeta$ (`FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere`). If the request is model-generated, the simulator is told its safeguard number under $g$ (`SpecOnTensors.bits`). Otherwise it is told that the request isn't model-generated.
- If each request has the same safeguard number under all weights under which it is model-generated, then $S$ has zero knowledge on requests in scope with error $\zeta$ (`FlashProve0160.ZeroKnowledgeOn`). -/
theorem exactScoresInFirstVersionNotion
    (pp : SeparatedParameters validityChecker.core translator.core)
    (score : ℕ) (listed : score ∈ pp.onTensors.scores) (exact : 7 ∣ score)
    (g : pp.published.iop.Safeguard) (H : HonestProvers pp.published.iop) :
    let I := pp.published.translated
    let S := I.firstVersion pp.onTensors H score g
    let IsEmpty {Layout}
        (π : (Layout × IndexKey × ProofStrings) × ℕ × Bytes) :=
      let ((_, sent), rest) := π
      sent = ({}, ProofStrings.empty) ∧ rest = (0, [])
    (∀ w x y, I.iop.WellFormed (0 :: x) y → ∀ r,
      ProofRequest.Carries ⟨x, y, score, 0⟩ r → ∀ j < y.length,
      S.nextToken w (x ++ y.take j) =
        some (sampledToken (pp.onTensors.run (I.weights w)) r.seed r.temperature
          (r.prompt ++ r.reply.take j))) ∧
    (FlashProve0160.Sound S FlashProve0160.finalSoundnessError ∧
      FlashProve0160.SoundAndBinding S FlashProve0160.finalBindingError ∧
      FlashProve0160.SoundAndBinding S finalSoundnessError ∧
      ∀ hash C x y π, IsEmpty π →
        (S.verify C x y π).toRandomized.run hash = PMF.pure false) ∧
    ∀ description join, ∀ bound ∈ validityChecker.core.checkProverDescription
        pp.description description,
      ⟨H, join⟩ ∈ I.provers description .univ →
      let Covered x y :=
        pp.onTensors.Permits ⟨x, y, score, 0⟩ ∧ I.iop.WellFormed (0 :: x) y
      let Proved w x y := Covered x y ∧ S.IsModelOutput w x y
      FlashProve0160.CompleteOn S (fun _ => Covered) 0 ∧
      FlashProve0160.HandsOutNoProof S
        (fun w (x, y) => ¬ Proved w x y) IsEmpty ∧
      FlashProve0160.AtEveryRequest.WithinBudget S (2 ^ 56) ∧
      let ζ n k := if k ≤ min bound.batches (2 ^ 15)
        then zeroKnowledgeErrorAt n k else 1
      let bits w x y :=
        pp.onTensors.bits (I.weights w) (I.safeguard g) ⟨x, y, score, 0⟩
      FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S (fun _ => True)
        (fun w (x, y) => if Proved w x y then some (bits w x y) else none) ζ ∧
      ((∀ w w' x y, Proved w x y → Proved w' x y →
          bits w x y = bits w' x y) →
        FlashProve0160.ZeroKnowledgeOn S (fun _ => Covered) ζ) := by
  with_reducible_and_instances exact @Proved.exactScoresInFirstVersionNotion _ pp score listed exact g H

end Statements
