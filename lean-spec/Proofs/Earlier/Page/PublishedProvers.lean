-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Proofs.Earlier.Page.ArgumentGames
import Proofs.Earlier.Page.BatchCompiler
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The compiler: honest committer and prover.** Let honest provers (`HonestProvers`) and a map $\mathsf{join} \colon \mathcal T^2 \to \mathcal T$ be given. This prover (`BatchArgument.Prover`) has all pairs $(w, g)$ in its domain. It computes commit outputs and proofs with $\bar H$ (`decides`).

It draws $\rho_1 \in \mathcal T$ and a table of salts $T$ (`drawSalts`, $l = 32$). With $\mathsf{EP}(w, \rho_1, \bot)$, and $T$ for both tables, it computes the _commit output_ of $w$ (`Encoding.commitOutput`), making the index of the commit proof again. It publishes the split commit string (`Encoding.split`).
It draws $\rho_2, T_2$ likewise and puts $\rho = \mathsf{join}(\rho_1, \rho_2)$ and $T'(i, j, j') = T_2(4 + i, j, j')$. It does the same for $g$, with $\mathsf{EP}'(w, g, \rho, \bot)$ and $T'$. It keeps $w, g, \rho$, both commit outputs, and the table $T^*$ that is $T$ at $i < 4$ and $T_2$ at $i \ge 4$.
The openings are $(w, (\omega, T))$ and $(g, (\omega', T'))$, with $\omega, \omega'$ from these encoding provers.
It draws $\rho' \in \mathcal T'$ and new salts $T_3$ ($l = 32$), computes the commit outputs for $w, g, \rho, \rho', T^*, T_3$ (`HonestProvers.commitOutputs`), which replace the kept ones, and publishes the split link proofs. Before the first renewal, $\rho' = \bot$.
Let $\mathsf{pk} = (p, \mathsf{ci})$. For $\phi(r_i) = (x, y, c, b)$ (`HolographicProtocol.compileBatches`) let $m_i = (c \| x, y)$, and $m_i = ((0), ())$ at $r_i = \bot$. It draws $\tau$ for $p$ and new salts ($l = 40$), and proves $\vec m$ with $\mathsf{OP}_p(w, g, \rho, \rho', \tau, \vec m)$ (`HolographicProtocol.proveBatch`), from the kept commit outputs. Their working-copy strings go into the shared proof. It refuses no request and doesn't count proving steps, which an implemented prover has to do. -/
def HolographicProtocol.argumentProver (P : HolographicProtocol)
    {R : IndexedRelation} {spec : R.Spec} {model constraints request}
    (H : HonestProvers P) (join : H.Tape → H.Tape → H.Tape) :
    (P.compileBatches spec model constraints request).Prover :=
  let later (salts : Salts) : Salts
    | (group, index) => salts (4 + group, index)
  let joined (old new : Salts) : Salts
    | (group, index) => (if group < 4 then old else new) (group, index)
  let message (r : R.Request) :=
    let r := request r; (r.score :: r.prompt, r.output)
  let messageIn (slot : Option R.Request) := slot.elim ([0], []) message
  { Model := P.Weights, Constraints := P.Safeguard
    model, constraints, InDomain _ _ := True
    ModelState := P.Weights × H.Tape × Salts × CommitOutput
    commitModel _ w := do
      let ρ ← H.sampleTape
      let salts ← drawSalts 32
      let made ← withWorkFallback do
        P.weights.commitOutput (ofSafeguard := false)
          (linking := false) (← P.drawString) w
          (H.modelCommitter w ρ none) salts salts
      pure (P.weights.split made.commitment made.proof, w, ρ, salts, made)
    State := P.Secrets × (H.Tape × Salts) × Option H.LinkTape ×
      ForBoth CommitOutput
    commitConstraints
      | _, (w, first, old, made), g => do
        let ρ := join first (← H.sampleTape)
        let new ← drawSalts 32
        let made' ← withWorkFallback do
          P.safeguard.commitOutput (ofSafeguard := true)
            (linking := false) (← P.drawString) g
            (H.safeguardCommitter (w, g) ρ none) (later new) (later new)
        pure (P.safeguard.split made'.commitment made'.proof,
          (w, g), (ρ, joined old new), none, made, made')
    modelOpening
      | (w, ρ, salts, _) =>
        (w, (H.modelCommitter w ρ none).randomness, salts)
    constraintsOpening
      | (x, (ρ, salts), _) =>
        (x.safeguard, (H.safeguardCommitter x ρ none).randomness, later salts)
    renew
      | (x, (ρ, salts), _) => do
        let ρ' := some (← H.sampleLinkTape)
        let (made, made') ← withWorkFallback
          (H.commitOutputs x ρ ρ' salts (← drawSalts 32))
        pure ((P.weights.split made.commitment made.proof,
            P.safeguard.split made'.commitment made'.proof),
          x, (ρ, salts), ρ', made, made')
    prove
      | (p, index), (x, (ρ, salts), ρ', made), batch => do
        let messages := batch.map messageIn
        let τ ← H.sampleBatchTape p
        let (string, parts) ← withWorkFallback
          (P.proveBatch p index made messages
            (H.onlineProver p x ρ ρ' τ messages) (← drawSalts 40))
        pure (((made.weights.copy, made.safeguard.copy, string), parts),
          x, (ρ, salts), ρ', made) }

/-! **Specified argument provers.** The _specified argument provers_ of $P = (\Pi, \mu, \mu', \mathcal P)$ form the set $\{\operatorname{Prov}_\Pi(\Phi, \mathsf{join}) : (\Phi, \mathsf{join}) \in \mathcal P\}$ of provers (`HolographicProtocol.argumentProver`) for $\operatorname{Arg}(P)$. -/
def ExplicitProtocol.argumentProvers {claim} (P : ExplicitProtocol claim) :
    Set P.batchArgument.Prover :=
  {prover | ∃ x ∈ P.provers, prover = P.iop.argumentProver x.provers x.join}

/-! **Specified argument provers of same-weights proofs.** The _specified argument provers_ are the provers (`HolographicProtocol.argumentProver`) of the honest provers of the protocol, on its domain. They don't renew: $\mathsf{Renew}$ returns zero digests and empty strings. -/
def ExplicitSameWeights.argumentProvers (T : ExplicitSameWeights) :
    Set T.batchArgument.Prover :=
  {prover | ∃ x ∈ T.provers, prover =
    { T.iop.argumentProver (R := equalModels) (spec := ()) (model := T.model)
        (constraints := T.reference) (request := id) x.provers x.join with
      InDomain w m := (w, m) ∈ T.domain
      renew state := let empty := ((0, []), []); pure ((empty, empty), state) }}

end Statements
