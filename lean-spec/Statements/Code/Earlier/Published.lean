-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Common
import Statements.Code.PublishedClasses
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The published protocols and their claims.** Each _published protocol_ has a name, a protocol claim (`ProtocolClaim`), a _class digest_, which is a string, and a _batch size_ for each declared length. For each name, a line gives the name of its model class (`publishedClasses`), the declared lengths, the proof bound and the commitment numbers. No theorem says which length variant has which number. -/
inductive Published
  | fastest
  | fastestPacked
  | fastestQuiet
  | fastestClassifier
  | fastest8K
  | fastest8KPacked
  | fastest8KClassifier
  | fastest256K
  | bf16
  | bf16Packed
  | bf16Classifier
  | bf168K
  | bf168KPacked
  | bf164KClassifier
  | bf1616K128KTotals
  | bf1616K128K
  | bf16Alone
  | bf168KAlone
  | hiddenBf16
  | hiddenBf168K
  | hidden
  | hidden8K
  | hidden128K
def Published.claim : Published → ProtocolClaim :=
  let of name :=
    ProtocolClaim.mk (publishedClasses name).1 (publishedClasses name).2
  fun
  | fastest => of "fastest" [1024] ⟨19342, 18989⟩ ⟨0, 0⟩
  | fastestPacked => of "fastest" [1024] ⟨19342, 18989⟩ ⟨0, 0⟩
  | fastestQuiet => of "fastest-quiet" [1024] ⟨19342, 18989⟩ ⟨0, 2⟩
  | fastestClassifier => of "fastest-classifier" [1024] ⟨19342, 18989⟩ ⟨0, 1⟩
  | fastest8K => of "fastest" [1024, 2048, 4096, 8191] ⟨19342, 18989⟩ ⟨0, 0⟩
  | fastest8KPacked =>
    of "fastest" [1024, 2304, 4096, 8191] ⟨19342, 18989⟩ ⟨0, 0⟩
  | fastest8KClassifier =>
    of "fastest-classifier" [1024, 2048, 4096, 8191] ⟨19342, 18989⟩ ⟨0, 1⟩
  | fastest256K =>
    of "fastest" [16384, 32768, 65536, 131072, 262144] ⟨18990, 18989⟩ ⟨0, 0⟩
  | bf16 => of "bf16" [1024] ⟨20086, 10340⟩ ⟨1, 3⟩
  | bf16Packed => of "bf16" [1024] ⟨20086, 10340⟩ ⟨1, 3⟩
  | bf16Classifier => of "bf16-classifier" [1024] ⟨20086, 10340⟩ ⟨1, 4⟩
  | bf168K => of "bf16" [1024, 2048, 4096, 8191] ⟨20086, 10340⟩ ⟨1, 3⟩
  | bf168KPacked => of "bf16" [1024, 2304, 4096, 8191] ⟨20086, 10340⟩ ⟨1, 3⟩
  | bf164KClassifier =>
    of "bf16-classifier" [1024, 2048, 4096] ⟨20086, 10340⟩ ⟨1, 4⟩
  | bf1616K128KTotals =>
    of "long-bf16" [16384, 32768, 65536, 131072] ⟨19707, 10340⟩ ⟨1, 3⟩
  | bf1616K128K =>
    of "long-bf16" [16384, 32768, 65536, 131072] ⟨19707, 10340⟩ ⟨1, 3⟩
  | bf16Alone => of "bf16-alone" [1024] ⟨20086, 10340⟩ ⟨2, 5⟩
  | bf168KAlone =>
    of "bf16-alone" [1024, 2048, 4096, 8192] ⟨20086, 10340⟩ ⟨2, 5⟩
  | hiddenBf16 => of "hidden-bf16" [1024] ⟨17703, 7972⟩ ⟨3, 6⟩
  | hiddenBf168K =>
    of "hidden-bf16" [1024, 2048, 4096, 8192] ⟨17703, 7972⟩ ⟨3, 6⟩
  | hidden => of "hidden" [1024] ⟨19342, 18989⟩ ⟨4, 7⟩
  | hidden8K => of "hidden-8K" [1024, 4096, 8191] ⟨19342, 18989⟩ ⟨5, 8⟩
  | hidden128K =>
    of "hidden-128K" [16384, 32768, 65536, 131072] ⟨19342, 18989⟩ ⟨6, 9⟩
def Published.digest : Published → String
  | fastest | fastestPacked | fastest8K | fastest8KPacked | fastest256K =>
    "f94b188f0db9b382ba74218c1cfa3994e3a059dbeeba21a16ae3c58acd90bee7"
  | fastestQuiet =>
    "6d443c47035ac7749ab1606dc8c5396d29cf440aa8b21ebd4a3c7d0eb032444f"
  | fastestClassifier | fastest8KClassifier =>
    "babc046fe7f2312961f5703110ff42e7f3570cc5d40eeacb77d8ea308d8bcfaf"
  | bf16 | bf16Packed | bf168K | bf168KPacked =>
    "40d8fc27dbc4c9dcb12f1fd6c818a3406c39fc139adbe8e5683872b1a0d9970e"
  | bf16Classifier | bf164KClassifier =>
    "f0d217d98ef6fb57ab8880ea65450cc1b0daa98f0f6b341ff9afd3ba3af56ec8"
  | bf1616K128KTotals | bf1616K128K =>
    "917d22ec55e0660b944cd4e5336de0dac044a53b5921750e0015def8523ef36e"
  | bf16Alone | bf168KAlone =>
    "7cbd7356120fb2f0ba084c94f7b27d1775df999f51bffe8e58f84b406ed6b293"
  | hiddenBf16 | hiddenBf168K =>
    "1113a054ed96f2c7bc3bcbc34b33120210e2be8654cdc9417aeab37913016a22"
  | hidden =>
    "27ebf8035bd046ab095ac66c70e8a2fd65fef87e6de89b632df5ac4533b18624"
  | hidden8K =>
    "4cac5d4f5c2d94b7321c6f6d21d4c136a8e260b7d6ef0c7b7f1e729d46144506"
  | hidden128K =>
    "7ac46a227144f406f60b43a3c6e8b26139f2bd93632008ad18ed14712a22a1ae"
def Published.batchSizes : Published → List ℕ
  | fastest => [344]
  | fastestPacked => [344]
  | fastestQuiet => [344]
  | fastestClassifier => [168]
  | fastest8K => [344, 152, 64, 24]
  | fastest8KPacked => [344, 136, 64, 24]
  | fastest8KClassifier => [168, 80, 32, 8]
  | fastest256K => [8, 4, 2, 1, 1]
  | bf16 => [104]
  | bf16Packed => [104]
  | bf16Classifier => [48]
  | bf168K => [104, 48, 16, 8]
  | bf168KPacked => [104, 40, 16, 8]
  | bf164KClassifier => [48, 24, 8]
  | bf1616K128KTotals => [8, 4, 2, 1]
  | bf1616K128K => [8, 4, 2, 1]
  | bf16Alone => [104]
  | bf168KAlone => [104, 48, 16, 8]
  | hiddenBf16 => [104]
  | hiddenBf168K => [104, 48, 16, 8]
  | hidden => [288]
  | hidden8K => [288, 48, 16]
  | hidden128K => [8, 4, 2, 1]

/-! **Restricted protocols.** These published protocols are _restricted_. In the code of "The published protocols" of STATEMENTS.html they have no specified provers (`ExplicitProtocol`), so all statements on specified provers are empty for them. Their provers are in "Restricted length variants for long token sequences in bf16" of STATEMENTS.html and, on shared commitments, in "Linked use: batches and same-weights proofs on shared commitments" of STATEMENTS.html. -/
def Published.restricted : List Published :=
  [bf1616K128K]

/-! **Groups on one commitment.** These are lists of published protocols whose batch provers run on one commitment to weights, each list with a number of link proofs. -/
def Published.together : List (List Published × ℕ) :=
  [([fastest, fastestPacked, fastestQuiet, fastestClassifier, fastest8K,
      fastest8KPacked, fastest8KClassifier, fastest256K], 26),
   ([bf16, bf16Packed, bf16Classifier, bf168K, bf168KPacked, bf164KClassifier,
      bf1616K128KTotals], 26),
   ([bf16Alone, bf168KAlone], 26),
   ([hiddenBf16, hiddenBf168K], 26),
   ([hidden], 26),
   ([hidden8K], 26),
   ([hidden128K], 26)]

/-! **Batch provers that run together.** Take several published protocols, each with a chosen proof bound (`ChosenProofBound`). They _run together_ if they form one of the lists in `Published.together`, and each chosen proof bound has the number of link proofs of the list and is dominated by the proof bound of its protocol (`ProofBound.Covers`). -/
def Published.RunTogether {n : ℕ} (name : Fin n → Published)
    (chosen : Fin n → ChosenProofBound) : Prop :=
  ∃ links, (List.ofFn name, links) ∈ Published.together ∧
    ∀ i, (chosen i).links = links ∧ (name i).claim.bound.Covers (chosen i)

/-! **The type of the published protocols.** This type has, for each name (`Published`), an explicit protocol for its claim (`ExplicitProtocol`). For Section 2 it also has, for several names and a set of joint secrets, a set of joint provers (`JointProvers`), the _specified joint provers_. They need not be specified provers, and may depend on the weights. -/
structure PublishedProtocols where
  protocol : ∀ name : Published, ExplicitProtocol name.claim
  jointProvers : ∀ {last : ℕ} (name : Fin (last + 1) → Published),
    let P i := (protocol (name i)).iop
    Set (∀ i, (P i).Secrets) → Set (JointProvers P)

/-! **Soundness for many proofs, under any keys and link proofs.** For each name, let $\mathcal E$ and $\mathcal E'$ map a digest and a query log to a model, or to a constraint set, or to nothing. They are _sound for many proofs_ with error $\varepsilon$ if for each $l$ the following check is rarely fooled over many submissions (`RarelyFooledRepeatedly`) with error $\varepsilon(l, \cdot, \cdot)$.

The commitments are a digest $C$ for the model and $l$ digests for constraints. A submission is a name, a request to prove $r$, a proof for the IOP of this name (`HolographicProtocol.Proof`) and an opening. Let $C'$ be the digest for the constraints in the proof (`ProofStrings`). The response says whether the full request check (`HolographicProtocol.checkAll`) decides yes (`decides`) for $C$ and $C'$.
For a query log $Q$, a submission is wrong if the response is yes and the following fails, for the model class and the extractors of the name. $\mathcal E(C, Q)$ is a member for which $r$ meets its score (`ProofRequest.MeetsScore`). If $C'$ is one of the $l$ digests, $r$ is the encoding (`encode`) of a request that is satisfied (`IndexedRelation.Holds`) for this model and a constraint set $\mathcal E'(C', Q)$. -/
def PublishedProtocols.SoundForManyProofs (S : PublishedProtocols)
    (E : Published → Commitment → Trace → Option KL.Eval.LanguageModel)
    (E' : Published → Commitment → Trace → Option KL.Eval.ConstraintSet)
    (ε : (l queries proofs : ℕ) → ℝ≥0∞) : Prop :=
  ∀ l, RarelyFooledRepeatedly
    (fun (C, (_ : Fin l → Commitment)) (⟨name, r, proof, opening⟩ : Σ name,
        ProofRequest × (S.protocol name).iop.Proof × Bytes) =>
      decides ((S.protocol name).iop.checkAll C
        proof.strings.safeguardCommitment r proof opening))
    (fun (C, named) Q ⟨name, r, proof, _⟩ passes =>
      let (s, C') := (name.claim.spec, proof.strings.safeguardCommitment)
      passes ∧ ¬ ∃ M ∈ E name C Q, KL.Eval.IsMember s M ∧ r.MeetsScore s M ∧
        (C' ∈ Set.range named → ∃ B ∈ E' name C' Q,
          ∃ x, encode s x = r ∧ classRelation.Holds s M B x)) (ε l)

end Statements
