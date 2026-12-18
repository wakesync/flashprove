-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Statements.Code.WrittenForms
import KL.FinalOnceSetsRun
import Proofs.Earlier.Digests
import Proofs.Earlier.HonestService
import Proofs.Earlier.Lengths
import Proofs.Earlier.VerifierDescription
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Weights with the same outputs.** Weights of two verifier descriptions (`ParsedVerifierDescription`) _have the same outputs_ if they have the same logits and next tokens, and the same valid outputs among the requests that are well formed for both. -/
def SameOutputs {V V' : ParsedVerifierDescription}
    (w : V.iop.Weights) (w' : V'.iop.Weights) : Prop :=
  (V.parameters 0).logits w = (V'.parameters 0).logits w' ∧
  V.iop.nextToken w = V'.iop.nextToken w' ∧
  ∀ x y, V.iop.WellFormed x y → V'.iop.WellFormed x y →
    (V.iop.ValidOutput w x y ↔ V'.iop.ValidOutput w' x y)

/-! **Extractors that give one safeguard.** Let each verifier description of a family have an extractor for safeguards. The extractors _give one safeguard_ if the following holds for any two members with equal commit-key labels for the safeguard, unless the written forms of their length variants $0$ for the safeguard (`writtenForm`) differ and have the same hash (`writtenHash`). These written forms are equal, and safeguards that are extracted from one commitment and one query log are equal as arrays (`arrayOf`). -/
def GiveOneSafeguard {ι : Type} (V : ι → ParsedVerifierDescription)
    (E' : ∀ i, Commitment → Trace → Option (V i).iop.Safeguard) :
    Prop :=
  let form i := writtenForm ((V i).contents 0) true
  ∀ i j, (V i).iop.safeguard.label = (V j).iop.safeguard.label →
    Set.InjOn writtenHash {form i, form j} →
    form i = form j ∧ ∀ C Q, ∀ g ∈ E' i C Q, ∀ g' ∈ E' j C Q,
      arrayOf g.1 = arrayOf g'.1

/-! **Catalogs: verifier descriptions on one commitment.** A _catalog_ is a nonempty finite list of verifier descriptions (`ParsedVerifierDescription`), its _members_, which are numbered from $0$. -/
structure Catalog where
  last : ℕ
  member : Fin (last + 1) → ParsedVerifierDescription

/-! **The protocols of a catalog.** Each member has its protocol (`ParsedVerifierDescription.iop`). -/
abbrev Catalog.iop (K : Catalog) (i : Fin (K.last + 1)) :
    HolographicProtocol :=
  (K.member i).iop

/-! **The weights of a catalog.** _Weights of a catalog_ consist of weights for each member, which are all equal as arrays (`arrayOf`). -/
abbrev Catalog.Weights (K : Catalog) : Type :=
  {w : ∀ i, (K.iop i).Weights // ∀ i, arrayOf (w i).1 = arrayOf (w 0).1}

/-! **The ending of a member.** The _ending_ of a member is that of the name of its length variant $0$ (`longContextSuffix`). -/
abbrev Catalog.ending (K : Catalog) (i : Fin (K.last + 1)) : String :=
  longContextSuffix ((K.member i).contents 0).layout.lineup

/-! **Valid outputs of a catalog.** An output is _valid_ with a prompt for weights of a catalog if the two are well formed for some member, and the output is valid in every such member. It is valid _among_ some of the members if this holds with these alone. -/
def Catalog.ValidOutput (K : Catalog) (w : K.Weights)
    (x y : List Token) (among : Set (Fin (K.last + 1)) := .univ) :
    Prop :=
  (∃ i ∈ among, (K.iop i).WellFormed x y) ∧ ∀ i ∈ among,
    (K.iop i).WellFormed x y → (K.iop i).ValidOutput (w.1 i) x y

/-! **Catalogs with one commit-key label.** For each member of a catalog (`Catalog`), take the written form of length variant $0$ for the weights (`writtenForm`). The catalog _has one commit-key label_ if the following holds.
The members' commit-key labels for the weights (`Encoding`) are equal. If a member's written form differs from that of member $0$, so does its hash under BLAKE2b (`writtenHash`).
The weights of each member extend to weights of the catalog (`Catalog.Weights`), or no member fixes a part of the weights (`ParsedVerifierDescription.FixNothing`). -/
def Catalog.HasOneLabel (K : Catalog) : Prop :=
  let s i := writtenForm ((K.member i).contents 0) false
  (∀ i, (K.iop i).weights.label = (K.iop 0).weights.label ∧
    Set.InjOn writtenHash {s 0, s i}) ∧
  ((∀ i w, ∃ all : K.Weights, all.1 i = w) ∨
    ∀ i, (K.member i).FixNothing)

/-! **Catalogs that are read without a collision.** A catalog (`Catalog`) is _read without a collision_ if the verifier program reads each length variant of each member from some named byte strings, such that the following holds.
The implementation lists some of the strings that the program hashes to validate the digests in a length variant. They include the written form for the weights (`writtenForm`) and the data of the index. Among these strings, for all length variants together, different ones have different hashes under BLAKE2b (`writtenHash`).
For each secret, the commit IOPs of all members have an index (`Encoding`), or none has. The implementation also lists the strings that describe the indices of a length variant, and different ones among these have different hashes. -/
def Catalog.IsRead (K : Catalog) : Prop :=
  let F i := (K.member i).variant
  (∃ raw : ∀ i, Fin ((K.member i).last + 1) → KL.Main.Sources,
    (∀ i j, ∃ pin spec tokens,
      (F i j).Read pin (raw i j) spec tokens) ∧
    Set.InjOn writtenHash {x | ∃ i j, x ∈
      KL.Bridge.Tie.digested (raw i j) (F i j).schedules (F i j).layout}) ∧
  (∀ i (ofSafeguard : Bool),
    let hasIndex i := let T := (F i 0).schedules
      (bif ofSafeguard then T.guard else T.model).part.near.isSome
    hasIndex i = hasIndex 0) ∧
  Set.InjOn writtenHash {x | ∃ i j, x ∈ (F i j).onceDigested}

/-! **The error amid other checks.** The _error amid other checks_, for $n$ hash queries by a cheating prover and $k$ checks, is
$$\frac{n}{2^{128}} + \frac{24 k + 1}{2^{124}} + \frac{24 (q + 1)(q + 2)}{2^{256}} + \frac{1}{2^{250}},$$
where $q = n + 2^{49} k$. It bounds the error of one verifier description while proofs for others are checked too, which count among the $k$. -/
def errorAmidOthers (n k : ℕ) : ℝ≥0∞ :=
  let q : ℝ≥0∞ := (n + 2 ^ 49 * k : ℕ)
  n / 2 ^ 128 + (24 * k + 1) / 2 ^ 124 +
    24 * (q + 1) * (q + 2) / 2 ^ 256 + 1 / 2 ^ 250

end Statements
