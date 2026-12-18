-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGPins.lean: an argument whose commitments are a pinned part of those of another. The other files come with the commit proofs, and each proof brings those that its key reads. Over any argument with links. -/
import KL.OnceKeys
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
variable {Key Model Safeguards Request Shown : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A}
variable (L) in
/-- What is pinned of each commitment, what its proof shows, what a key's verifier holds, what a proof brings for it, and the checks. -/
structure Pins where
  (Pinned CommitProof VerifierKey Brought Link : Type)
  (ofModel ofSafeguards : A.Commitment → Pinned)
  /-- For openings, which read the pinned part alone. -/
  (asModel asSafeguards : Pinned → A.Commitment)
  (showModel showSafeguards : A.Commitment × A.CommitProof → CommitProof)
  checkModel : A.ModelKey → Pinned → CommitProof → Check Unit
  checkSafeguards : A.SafeguardsKey → Pinned → CommitProof → Check Unit
  key : A.Keys → Key → VerifierKey
  brought : Key → A.Published → Brought
  link : VerifierKey → L.Link × L.LinkProof → Link
  check : VerifierKey → Pinned → Pinned → Brought → Option Link → Request → A.Proof → Check Unit
namespace Pins
variable (P : Pins L)
def keys (below : A.Keys) : (A.ModelKey × A.SafeguardsKey) × (Key → (Key × A.ProverKey) × P.VerifierKey) := (below.1, fun name => ((name, (below.2 name).1), P.key below name))
/-- **The argument.** Indexer, provider and openings are those below. The provider notes what it made, and hands each key's part of it with the proof. -/
def argument : Argument 256 Key Model Safeguards Request :=
  { A with
    ProverKey := Key × A.ProverKey
    VerifierKey := P.VerifierKey
    Commitment := P.Pinned
    CommitProof := P.CommitProof
    Proof := P.Brought × A.Proof
    ModelState := (A.Commitment × A.CommitProof) × A.ModelState
    State := A.Published × A.State
    index := A.index.bind fun below => .pure (below.map P.keys)
    commitModel := fun key model => (A.commitModel key model).bind fun out => .pure (P.ofModel out.1, P.showModel (out.1, out.2.1), (out.1, out.2.1), out.2.2)
    commitSafeguards := fun key st safeguards => (A.commitSafeguards key st.2 safeguards).bind fun out => .pure (P.ofSafeguards out.1, P.showSafeguards (out.1, out.2.1), (st.1, out.1, out.2.1), out.2.2)
    opensModel := fun key pinned => A.opensModel key (P.asModel pinned)
    opensSafeguards := fun key pinned => A.opensSafeguards key (P.asSafeguards pinned)
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    verifyModel := fun key pinned proof => decides (P.checkModel key pinned proof)
    verifySafeguards := fun key pinned proof => decides (P.checkSafeguards key pinned proof)
    prove := fun key st request => (A.prove key.2 st.2 request).bind fun out => .pure ((P.brought key.1 st.1, out.1), st.1, out.2)
    verify := fun key model safeguards request proof => decides (P.check key model safeguards proof.1 none request proof.2) }
/-- **Links** are made as below and shown whole. They aren't checked apart: step 7 checks the part that its key reads. -/
def linking : Linking P.argument where
  Link := L.Link × L.LinkProof
  LinkProof := Unit
  renew keys st := (L.renew keys st.2).bind fun out => .pure ((out.1, out.2.1), (), st.1, out.2.2)
  verifyLink _ _ _ _ _ := .pure true
  verifyOn key model safeguards link request proof := decides (P.check key model safeguards proof.1 (some (P.link key link)) request proof.2)
def published (below : A.Published) : P.argument.Published := ((P.ofModel below.1.1, P.showModel below.1), P.ofSafeguards below.2.1, P.showSafeguards below.2)
/-- **The simulator** is that below. It adds to each proof what it showed at its start. -/
def simulator (S : L.Simulator Shown) : P.linking.Simulator Shown where
  State := A.Published × S.State
  start := S.start.map (Option.map fun a => ((P.keys a.1.1, P.published a.1.2), a.1.2, a.2))
  answer st input := (S.answer st.2 input).map fun out => (out.1, st.1, out.2)
  prove st x shown := (S.prove st.2 x shown).map fun out => ((P.brought x.1 st.1, out.1), st.1, out.2)
  renew st := (S.renew st.2).map fun out => ((out.1, ()), st.1, out.2)
end Pins
end KL.Keyed
