-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnSteps.lean: kits on common commitments, for a verifier that reads one kit's files. The game on digests, and the steps of KL/KeyedNotion with digests for commitments. After KL/KeyedOnceKitsIndexed. Definitions. -/
import KL.KeyedOnceKitsIndexed
import KL.KeyedKitsSound
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing (Argument Linking Extractor Named)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
open Keyed.Proof.Sound in
/-- **A game on digests.** After an honest first step a party names digests, and then sends one message, which may follow the log. The chance that it is wrong, at the hash function behind the rule, is measurable and at most ε in the mean.
AnyFiles.After with any number of digests. The log holds the queries of the first step and of the stage that names the digests. -/
def OnDigests {P D X : Type} (pre : Det P) (Wrong : Hash → D → QueryLog → X → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (a b : ℕ) (C St Answer : Type) (committer : P → OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer), (∀ p, (committer p).QueryBound a) → (∀ c, (prover c).QueryBound b) →
    ∀ (name : C × St → D) (sent : (C × St) × QueryLog → Answer → X),
      let chance hash := prob (stages hash (pre.asExperimentStep.toCommitAndProve.bind committer) prover) {z | Wrong (endRule.on hash) (name z.1.1) z.1.2 (sent z.1 z.2)}
      Measurable chance ∧ ∫⁻ hash, chance hash ∂uniformRandomOracle ≤ ε (a + b)
namespace Kits.Outers
variable {K : Kits} (Y : K.Outers)

/-! ## What a cheater brings for one kit -/

/-- A one-time file (true marks the safeguard's) with tags and seals for the kit's one-time indexes; or prompt, output, all files of a proof with heads, tags, seals and links, and a bit check's files. -/
abbrev Brought (kit : K.Kit) : Type := ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ List Token × List Token × (Y.outer kit).Proof × List Bytes
variable {Y} in
/-- What the files of some slots read at the client's slot. -/
def readAt {kit : K.Kit} (h : Hash) (c : Commitment × Commitment) (π : (Y.outer kit).Proof) (evidence : List Bytes) : Option ℕ :=
  (Check.at h ((Y.outer kit).readSome c (π.1, π.2.1, { π.2.2.1 with client := [] }, π.2.2.2) evidence)).bind (·.lookup (number ((π.2.2.1.client.drop 1).take 4)))
/-- At the model's digest and that of the kit's safeguard: a one-time file passes under seals that are taken, and nothing is extracted; or the client's check passes, and output or read verdict is wrong. -/
def WrongAt (takes : ∀ _ : K.Kit, (Bool → Paths.Indexed Y.Tag) → Check Unit) (e : ∀ kit, Commitment → QueryLog → Option (K.Weights kit)) (e' : ∀ kit, Commitment → QueryLog → Option (K.Safeguard kit))
    (Valid : ∀ kit, Y.Mode kit → K.Weights kit → List Token → List Token → Prop) (IsVerdict : ∀ kit, Y.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop)
    (h : Hash) (kit : K.Kit) (c : Commitment × Commitment) (log : QueryLog) : Y.Brought kit → Prop
  | .inl (seals, false, file) => (Check.at h (takes kit seals) = some () ∧ Check.at h (Paths.Once.perhaps ((Y.outer kit).keys seals).1 (K.modes kit).model (K.modes kit).randomString c.1 (some file)) = some ()) ∧ e kit c.1 log = none
  | .inl (seals, true, file) => (Check.at h (takes kit seals) = some () ∧ Check.at h (Paths.Once.perhaps ((Y.outer kit).keys seals).2 (K.part kit) (K.modes kit).randomString c.2 (some file)) = some ()) ∧ e' kit c.2 log = none
  | .inr (prompt, output, π, evidence) => (π.2.2.1.safeguardCommitment = c.2 ∧ Check.at h ((Y.outer kit).check false c.1 prompt output π) = some ()) ∧
      ¬∃ w ∈ e kit c.1 log, ∃ g ∈ e' kit c.2 log, Valid kit π.1.1 w prompt output ∧ ∀ v ∈ readAt h c π evidence, IsVerdict kit π.1.1 w g prompt output v

/-! ## The steps -/

namespace Own
/-- A commitment is a list of digests: one for the model, and one for each master of safeguards. -/
abbrev Digests : Type := List Commitment
def modelDigest (c : Digests) : Commitment := c.headD default
def masterDigest (c : Digests) (master : Fin K.guards) : Commitment := c.getD master default
/-- Some kit's file is given, and each given file passes. -/
def eachGiven {α : Type} (files : K.Kit → Option α) (check : K.Kit → α → Check Unit) : Check Unit := do
  guard (∃ kit, (files kit).isSome)
  K.forAll fun kit => (files kit).elim (pure ()) (check kit)
/-- The file of this kit alone. -/
def only {α : Type} (kit : K.Kit) (file : α) : K.Kit → Option α := fun other => if other = kit then some file else none
/-- A kit's one-time files, cut at their heads, beside the digests that it reads. -/
def modelOf (kit : K.Kit) (c : Digests) (file : Bytes) : Sealed × Bytes := cut (headLength (K.modes kit).model) (modelDigest c, file)
def safeguardOf (kit : K.Kit) (c : Digests) (file : Bytes) : Sealed × Bytes := cut (headLength (K.part kit)) (masterDigest c (K.guardOf kit), file)
def checkModelAt (kit : K.Kit) (key : Option (Paths.Once (K.modes kit).Name)) (c : Digests) (file : Bytes) : Check Unit := let x := modelOf kit c file
  Once.checkUnder (K.modes kit).model (K.modes kit).randomString key x.1 x.2
def checkSafeguardAt (kit : K.Kit) (key : Option (Paths.Once (K.modes kit).Name)) (c : Digests) (file : Bytes) : Check Unit := let x := safeguardOf kit c file
  Once.checkUnder (K.part kit) (K.modes kit).randomString key x.1 x.2
/-- Kit, mode, class, tag and seal, and the commit keys of that kit. -/
abbrev VerifierKey : Type := Σ vk : (Y.seals.Place × ℕ) × Y.Tag × Bytes, Option (Paths.Once (K.modes vk.1.1.1).Name) × Option (Paths.Once (K.modes vk.1.1.1).Name)
variable {Y} in
/-- **Step 7** reads the files of the key's kit alone. Both one-time files come with the proof and pass; then the request passes on their heads, or on those of a link. -/
def checkAt (vk : VerifierKey Y) (c c' : Digests) (heads : Option (Bytes × Bytes)) (request : Request) (proof : (Bytes × Bytes) × Keyed.Proof) : Check Unit := do
  let kit := vk.1.1.1.1; let model := (modelOf kit c proof.1.1).1; let safeguard := (safeguardOf kit c' proof.1.2).1
  checkModelAt kit vk.2.1 c proof.1.1
  checkSafeguardAt kit vk.2.2 c' proof.1.2
  Indexed.checkRequest (Y.outer kit).inner (K.part kit) (K.Fits kit) (vk.1.1.1.2, vk.1.2.1) vk.1.2.2 vk.1.1.2 (model.1, heads.elim model.2 (·.1)) (safeguard.1, heads.elim safeguard.2 (·.2)) request proof.2
variable (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
/-- The argument of KL/KeyedOnceKitsIndexed, whose step 5 reads all kits' files. -/
abbrev Below := (Y.ahead provider key index).argument
abbrev Files (K : Kits) : Type := K.Kit → Bytes
def joined (sealed : K.Kit → Sealed) (proof : K.Kit → Bytes) : Files K := fun kit => (sealed kit).2 ++ proof kit
def keys (below : (Below Y provider key index).Keys) :=
  (below.1, fun name => let vk := (below.2 name).2; (((below.2 name).1, ⟨vk, (below.1.1.2 vk.1.1.1).1, (below.1.2.2 vk.1.1.1).1⟩) : (Below Y provider key index).ProverKey × VerifierKey Y))
/-- **The argument.** Indexer, provider and openings are those below. The provider publishes digests and each kit's whole one-time file, and hands the files of the key's kit with each proof. -/
def argument : Argument 256 Key K.Model K.Safeguards Request := let A := Below Y provider key index
  { A with
    VerifierKey := VerifierKey Y
    Commitment := Digests
    CommitProof := K.Kit → Option Bytes
    Proof := (Bytes × Bytes) × Keyed.Proof
    ModelState := Files K × A.ModelState
    State := (Files K × Files K) × A.State
    index := A.index.bind fun below => .pure (below.map (keys Y provider key index))
    commitModel := fun ck model => (A.commitModel ck model).bind fun out => let files := joined out.1 out.2.1; .pure ([(out.1 0).1], (some <| files ·), files, out.2.2)
    commitSafeguards := fun ck st safeguards => (A.commitSafeguards ck st.2 safeguards).bind fun out => let files := joined out.1 out.2.1
      .pure (.ofFn fun master => (out.1 (K.keeper master)).1, (some <| files ·), (st.1, files), out.2.2)
    opensModel := fun ck c => A.opensModel ck fun _ => (modelDigest c, [])
    opensSafeguards := fun ck c => A.opensSafeguards ck fun kit => (masterDigest c (K.guardOf kit), [])
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    verifyModel := fun ck c files => decides (eachGiven files fun kit => checkModelAt kit (ck.2 kit).1 c)
    verifySafeguards := fun ck c files => decides (eachGiven files fun kit => checkSafeguardAt kit (ck.2 kit).1 c)
    prove := fun pk st request => (A.prove pk st.2 request).bind fun out => .pure (((st.1.1 pk.1.1.1, st.1.2 pk.1.1.1), out.1), st.1, out.2)
    verify := fun vk c c' request proof => decides (checkAt vk c c' none request proof) }
/-- **Links.** The provider renews all kits. Each given link is checked, and step 7 wants that of its kit. -/
def linking : Linking (argument Y provider key index) := let L := (Y.ahead provider key index).linking
  { Link := K.Kit → Option (Bytes × Bytes)
    LinkProof := K.Kit → Bytes × Bytes
    renew := fun ck st => (L.renew ck st.2).bind fun out => .pure ((some <| out.1 ·), out.2.1, st.1, out.2.2)
    verifyLink := fun ck c c' link proof => decides (eachGiven link fun kit heads =>
      Once.checkLinks (K.part kit) ((ck.1.2 kit).1, (ck.2.2 kit).1) (modelDigest c, []) (masterDigest c' (K.guardOf kit), []) heads (proof kit))
    verifyOn := fun vk c c' link request proof => decides ((link vk.1.1.1.1).elim failure fun heads => checkAt vk c c' (some heads) request proof) }
/-- It reads the digests, and the queries of indexer and committer. -/
def extractor (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) : Extractor (argument Y provider key index) :=
  ⟨fun _ c => model (modelDigest c), fun _ c => safeguards (masterDigest c)⟩
/-- **The simulator** is the one below, and lays its files out in the same way. -/
def simulator (S : (Y.ahead provider key index).linking.Simulator Unit) : (linking Y provider key index).Simulator Unit where
  State := (Files K × Files K) × S.State
  start := S.start.map (Option.map fun ((below, (c, π), c', π'), st) => let files := (joined c π, joined c' π')
    ((keys Y provider key index below, ([(c 0).1], (some <| files.1 ·)), .ofFn fun master => (c' (K.keeper master)).1, (some <| files.2 ·)), files, st))
  answer := fun (files, st) input => (S.answer st input).map fun out => (out.1, files, out.2)
  prove := fun (files, st) x shown => (S.prove st x shown).map fun out => let kit := (key x.1).1.1; (((files.1 kit, files.2 kit), out.1), files, out.2)
  renew := fun (files, st) => (S.renew st).map fun out => (((some <| out.1.1 ·), out.1.2), files, out.2)
/-- Argument, links, extractor and simulator. -/
def named (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (S : (Y.ahead provider key index).linking.Simulator Unit) :
    Named 256 Key K.Model K.Safeguards Request Unit := ⟨argument Y provider key index, linking Y provider key index, extractor Y provider key index model safeguards, simulator Y provider key index S⟩
end Own
end Kits.Outers
end KL.Keyed
