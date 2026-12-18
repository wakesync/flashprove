-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Code.Boxes
import Statements.Surface.Slots
import Proofs.Bridge.CoreProved

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **Knowledge soundness with an unbounded extractor: commitments bind the committer to one model and one set of constraints, and accepted requests are satisfied.** There are extractors $\mathcal E_\nu, \mathcal E'_\nu$ for each name $\nu$ (`PublishedExtractors`) such that the following holds for all auxiliary files (`AuxiliaryFiles`).

For each $\nu$, the argument (`ExplicitProtocol.argument`) of the published protocol ("The published protocols" of STATEMENTS.html) has model and constraint binding and is knowledge sound (`BatchArgument.IsBinding`, `BatchArgument.IsKnowledgeSound`) with $\mathcal E_\nu, \mathcal E'_\nu$, which ignore headers (`ignoringHeader`), and the knowledge error for one proof (`knowledgeError`).
For each $\nu$, the commitments to weights and to safeguards (`HolographicIOP.commit`) bind the committer to their models and constraint sets (`BindsToValues`), with $\mathcal E_\nu$ and $\mathcal E'_\nu$ and the binding error (`bindingError`). This game has no indexer, like the next.
The published protocols are knowledge sound for many proofs (`PublishedProtocols.AreKnowledgeSoundForMany`) with these extractors and the knowledge error for many proofs (`knowledgeErrorForMany`). In this game the adversary picks a name for each submission. -/
theorem publishedArgumentsAreKnowledgeSound :
    ∃ X : PublishedExtractors, ∀ files,
    let S := publishedProtocols files
    (∀ name, let P := S name
      (let E := ignoringHeader (X.model name)
      let E' := ignoringHeader (X.constraints name)
      P.argument.IsBinding E E' knowledgeError ∧
        P.argument.IsKnowledgeSound E E' knowledgeError) ∧
      BindsToValues (P.iop.commit P.iop.weights) P.model (X.model name)
        bindingError ∧
      BindsToValues (P.iop.commit P.iop.safeguard) P.constraints
        (X.constraints name) bindingError) ∧
    S.AreKnowledgeSoundForMany X knowledgeErrorForMany := by
  with_reducible_and_instances exact @Bridge.publishedArgumentsAreKnowledgeSound

/-! **Completeness: valid requests are accepted.** Let $P$ be a published protocol ("The published protocols" of STATEMENTS.html) with model class $s$, and take its argument (`ExplicitProtocol.argument`) with indexer $\mathcal I$.

$\mathcal I$ makes at most $2^{54}$ queries. Let $M$ range over models, $B$ over constraint sets and $r$ over requests with safeguard bits (`classRelation`). $\mathsf{Holds}_s(M, B, r)$ says that $r$ is satisfied for $M$ and $B$ (`Relation`), $|r|$ counts the tokens of prompt and output, $\mathsf{add}(B)$ the added tokens (`KL.Eval.ConstraintSet.addedTokens`), and $(r)$ is the batch of $r$ alone (`BatchArgument`). For each declared length $\ell$ (`ProtocolName`) there is a key name $p$ (`KeySet`) with
$$\begin{aligned} &\forall M, B, r:\quad \mathsf{Holds}_s(M, B, r) \wedge |r| + \mathsf{add}(B) < \ell \\ &\qquad \implies p \text{ supports } (r). \end{aligned}$$
Unless $P$ is restricted (`ProtocolName`), it has specified provers (`ExplicitProtocol`). Each specified argument prover has the query bound $2^{55}$ (`BatchArgument.Prover.QueryBound`) and is complete for every proof bound (`BatchArgument.Prover.IsComplete`). For a restricted protocol this row is empty. -/
theorem publishedArgumentsAreComplete
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    let A := P.argument
    (A.index.toRandomized.QueryBound (2 ^ 54) ∧
      ∀ n size, (n, size) ∈ name.claim.lengthsAndBatchSizes →
        ∃ key, ∀ M B r, (classRelation P.spec).Holds M B r →
          r.text.length + B.addedTokens < n → A.Supports key [some r]) ∧
    (¬ name.IsRestricted → P.provers.Nonempty) ∧
    ∀ H ∈ P.provers, let prover := P.argumentProver H
      prover.QueryBound (2 ^ 55) ∧ ∀ bound, prover.IsComplete bound := by
  with_reducible_and_instances exact @Bridge.publishedArgumentsAreComplete files name

/-! **Zero knowledge: proofs reveal nothing more, and hide undisclosed requests apart from proving steps, batch layouts and slots.** Let $P$ be a published protocol, and $\mathsf b$ a proof bound, with $\mathsf b_{\mathsf{link}}$ renewals, that the proof bound of $P$ dominates (`ProofBound`, `ProtocolName`). There is a simulator (`StatefulSimulator`) by which every specified argument prover (`ExplicitProtocol.argument`), as a prover with a state for $\mathsf b$ (`BatchArgument.Prover.stateful`), has zero knowledge (`StatefulProver.IsZeroKnowledge`) under the indexer of the argument, with the zero-knowledge error for $\mathsf b_{\mathsf{link}}$ renewal steps (`zeroKnowledgeError`). For a restricted protocol (`ProtocolName`) the theorem is empty. -/
theorem publishedArgumentsAreZeroKnowledge
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    ∀ bound, name.claim.bound.Covers bound →
    ∃ simulator, ∀ H ∈ P.provers,
      ((P.argumentProver H).stateful bound).IsZeroKnowledge P.argument.index
        simulator (zeroKnowledgeError bound.links) := by
  with_reducible_and_instances exact @Bridge.publishedArgumentsAreZeroKnowledge files name

/-! **The explicit verifier accepts exactly what the verifier of the IOP accepts with BLAKE2b.** For each published protocol there is a map $\mathsf{lay}$ with two properties. It takes the number $i$ of a length variant and $b$, a byte string or $\bot$, and $\mathsf{lay}(i,b)$ is a batch layout or $\bot$.

For a batch layout $p$, let $\mathsf{pos}(p)$ be the position that $p$ gives in the list of indices and $\bar p$ its layout bytes (`HolographicIOP`). Let $b^\circ=b$ for a byte string $b$, and let $\bot^\circ$ be empty. For all $p$,
$$\begin{array}{l}\exists i,b:\ \mathsf{lay}(i,b)=p,\\ \forall i,b:\ \mathsf{lay}(i,b)=p\implies i=\mathsf{pos}(p)\wedge b^\circ=\bar p.\end{array}$$
Let the explicit verifier ("The explicit verifiers (Lean)" of STATEMENTS.html, `ExplicitVerifier`) be given $i$, $b$, an index key $\mathsf{ik}$, commitments $C, C'$, a proof-string tuple $\Psi$, a list of requests to prove with slot proofs, and a list of requests by slot. For each entry of the two lists it returns $1$ if $p = \mathsf{lay}(i,b)$ isn't $\bot$ and a check passes at BLAKE2b (`Check.Passes`, `blake2bHash`) on $C$, $C'$, the entry and the proof $(p, \mathsf{ik}, \Psi)$, and $0$ otherwise. On the first list this is the full request check (`HolographicIOP.checkAll`), and on the second the check without prompt and output (`HolographicIOP.checkWithoutMessages`). -/
theorem explicitVerifiersDecideAsCompiled
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := (publishedProtocols files name).iop
    ∃ read : (variant : ℕ) → Option Bytes → Option P.BatchLayout,
      ((∀ p, ∃ i bytes, read i bytes = some p) ∧
        ∀ i bytes, ∀ p ∈ read i bytes, P.indexOf p = i ∧
          P.layoutBytes p = bytes.getD []) ∧
      ∀ i bytes key C C' shared requests bySlot,
        let passes (check : P.Proof → Check Unit) : Bool :=
          ∃ p ∈ read i bytes, (check ⟨p, key, shared⟩).Passes blake2bHash
        let accepted : ProofRequest × SlotProof → Bool
          | (r, part) => passes (P.checkAll C C' r · part)
        let opened x := passes (P.checkWithoutMessages C C' x)
        explicitVerifier files name i bytes key C C' shared requests bySlot =
          (requests.map accepted, bySlot.map opened) := by
  with_reducible_and_instances exact @Bridge.explicitVerifiersDecideAsCompiled files name

/-! **The indexer's keys pass the key check.** Take a published protocol ("The published protocols" of STATEMENTS.html), any hash function $H$, and the indexer's keys under $H$ (`HolographicIOP.generateKeys`). The verifier key of each batch layout $p$ passes the key check at $p$ (`HolographicIOP.checkKey`). The checks of the commit keys for the weights and for the safeguard in their encodings (`Encoding.checkKey`) pass at $H$ (`Check.Passes`). -/
theorem publishedKeysPass (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := (publishedProtocols files name).iop
    ∀ hash, let keys := P.generateKeys.evaluate hash
      (∀ p, (P.keyPasses p (keys.verifierKey p)).evaluate hash = true) ∧
      (P.weights.checkKey keys.modelKey).Passes hash ∧
      (P.safeguard.checkKey keys.constraintsKey).Passes hash := by
  with_reducible_and_instances exact @Bridge.publishedKeysPass files name

/-! **The full request check equals the checks of keys, commitments and request in a row.** Let $\Pi$ be an IOP (`HolographicIOP`). Take a hash function $H$, commitments $C$ to the weights and $C'$ to the safeguard, a request to prove $r$ (`ProofRequest`), a proof $\pi=(p,\mathsf{ik},\Psi)$ of a batch layout $p$, an index key $\mathsf{ik}$ (`IndexKey`) and a proof-string tuple $\Psi$ (`HolographicIOP.checkBatch`), and a slot proof $\sigma$ (`HolographicIOP.checkSlot`). For each secret, with its encoding and commitment, let $\mathsf{ck}$ be the commit key, $\mathsf{cs}$ the commit string and $\mathsf{lp}$ the link proof or $\bot$ among its strings in $\Psi$ (`SecretStrings`). For this commitment, split $\mathsf{cs}$ into $(\hat C_1,\pi_1)$ and $\mathsf{lp}\ne\bot$ into $(\hat C_2,\pi_2)$, each a commitment with header and a proof (`Encoding.split`). Let $\mathsf{LV}^H$ be the link verifier of the encoding (`HolographicIOP.commitmentScheme`). The _commitment check_ of the secret passes if $\mathsf{cs}$ passes with $\mathsf{ck}$ under $H$ (`HolographicIOP.acceptsCommitString`), and $\mathsf{lp}=\bot$ or $\mathsf{LV}^H(\mathsf{ck},\hat C_1,\hat C_2,\pi_2)=1$.
Its _latest commitment_ is $\hat C_2$ if $\mathsf{lp}\ne\bot$, else $\hat C_1$.
Let $\hat C,\hat C'$ be the latest commitments of weights and safeguard, and $\pi^\circ$ the two working-copy strings and the batch string of $\Psi$. Let $\mathsf{KC}^H_p$ be the key check at $p$ (`HolographicIOP.checkKey`) and $\mathcal V_\Pi^H$ the verifier of a request (`HolographicIOP.verifyRequest`). The full request check (`HolographicIOP.checkAll`) passes at $H$ (`Check.Passes`) on $(C,C',r,\pi,\sigma)$ if and only if both commitment checks pass and
$$\mathsf{KC}^H_p(\mathsf{ik})=1\ \wedge\ \mathcal V_\Pi^H(p,\mathsf{ik},\hat C,\hat C',r,\pi^\circ,\sigma)=1.$$ -/
theorem checkAllInSteps (P : HolographicIOP) (hash : Hash)
    (C C' : Commitment) (r : ProofRequest) (p : P.BatchLayout)
    (key : IndexKey) (π : SharedProof) (part : SlotProof) :
    let Pass {role Secret} (S : Encoding role Secret) C
        (own : SecretStrings) : Prop :=
      (P.acceptsCommitString S C
        (own.key, own.commitString)).evaluate hash = true ∧
      ∀ link ∈ own.link,
        let ((first, _), (cm, proof)) :=
          (S.split C own.commitString, S.split C link)
        ((P.commitmentScheme S id).links own.key first cm
          proof).evaluate hash = true
    let current {role Secret} (S : Encoding role Secret) C
        (own : SecretStrings) :=
      let (cm, _) := S.split C (own.link.getD own.commitString); cm
    (P.checkAll C C' r ⟨p, key, π⟩ part).Passes hash ↔
      (P.keyPasses p key).evaluate hash = true ∧
      Pass P.weights C π.weights ∧
      Pass P.safeguard C' π.safeguard ∧
      (P.verifyRequest p key (current P.weights C π.weights)
        (current P.safeguard C' π.safeguard) r
        (π.weights.copy, π.safeguard.copy, π.batch)
        part).evaluate hash = true := by
  with_reducible_and_instances exact @Bridge.checkAllInSteps P hash C C' r p key π part

/-! **Checks and commitments make few queries, and private parts name their slots.** Let $P$ be a published protocol ("The published protocols" of STATEMENTS.html).

Executed without the proof-of-work fallback (`workFallback`), the full request check (`HolographicIOP.checkAll`) and the check without prompt and output (`HolographicIOP.checkWithoutMessages`) make at most $2^{49}$ queries on any input.
A commitment to weights or to a safeguard (`HolographicIOP.commit`) is computed, without its commit proof, with at most $2^{50}$ queries.
Let $\mathcal P$ be the algorithm that proves batches (`BatchArgument.Prover`) of a specified argument prover (`ExplicitProtocol.argument`). Under any hash function and on any input, for each slot $i < 2^{32}$, the slot string in each private part that $\mathcal P$ returns for $i$ has the slot number $i$ (`slotNumber`). -/
theorem publishedChecksAreBoundedAndPartsNameSlots
    (files : AuxiliaryFiles) (name : ProtocolName) :
    let P := publishedProtocols files name
    (∀ C C' proof,
      (∀ r part, (P.iop.checkAll C C' r proof
        part).run.toRandomized.QueryBound (2 ^ 49)) ∧
      ∀ x, (P.iop.checkWithoutMessages C C' x
        proof).run.toRandomized.QueryBound (2 ^ 49)) ∧
    ((∀ w ρ, (P.iop.commit P.iop.weights w
        ρ).toRandomized.QueryBound (2 ^ 50)) ∧
      ∀ g ρ, (P.iop.commit P.iop.safeguard g
        ρ).toRandomized.QueryBound (2 ^ 50)) ∧
    ∀ H ∈ P.provers, ∀ hash p key state batch proof part next,
      ((proof, part), next) ∈
        (((P.argumentProver H).prove p key state batch).run hash).support →
      ∀ slot < 2 ^ 32,
        let (slotString, _) := part slot; slotNumber slotString = slot := by
  with_reducible_and_instances exact @Bridge.publishedChecksAreBoundedAndPartsNameSlots files name

end Statements.Surface
