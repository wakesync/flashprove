-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootSystem.lean: kits under one root as the steps of KL/KeyedNotion.lean, with links. After KL/KeyedKitsSystem and KeyedKitsIndexed; no line-up is named. Definitions.
The model is the rows of the root. Each kit has a commitment to weights, its own or shared, and a twin that ties it to the root. Safeguards, requests and links are as for kits. -/
import KL.KeyedKitsIndexed
noncomputable section
namespace KL.Keyed.Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm)
open CommitAndProve.Preprocessing (Argument Linking Relation)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical

/-- A root over kits: its rows, how it opens, the check of each kit's twin, and the files that a start shows beside those of the kits. -/
structure Root (K : Kits) where
  (Rows Coins Files : Type)
  head : ℕ
  commit : Rows → Coins → DeterministicOracleAlgorithm Commitment
  compares : K.Kit → Commitment → Commitment → Bond.Given → DeterministicOracleAlgorithm Bool
  request : K.Kit → List Token × List Token
  posted : Files → Star.Posted
  made : Files → K.Kit → List Bytes
namespace Root
variable {K : Kits} (R : K.Root)
/-- The root and each kit. The safeguards have no root, and that place isn't read. -/
abbrev Told (K : Kits) : Type := Sealed × (K.Kit → Sealed)
/-- The rest of the root's one-time file and the names of its copy; for each kit the names of its copy and the twin's files. -/
abbrev Twins (K : Kits) : Type := (Bytes × Bytes) × (K.Kit → Bytes × List Bytes)
abbrev Shown (K : Kits) : Type := Twins K × (K.Kit → Bytes)
def noRoot : Sealed := (default, [])
def noTwins : Twins K := (([], []), fun _ => ([], []))

/-! ## The verifier of step 5 -/

/-- What klo reads for the twin of a kit. -/
def given (told : Told K) (shown : Shown K) (kit : K.Kit) : Bond.Given := let file := ((shown.1.2 kit).2.getD · [])
  ((R.request kit).1, (R.request kit).2, (⟨(told.2 kit).2 ++ shown.2 kit, (shown.1.2 kit).1, file 0, file 1, told.1.1, told.1.2 ++ shown.1.1.1, shown.1.1.2⟩, none, none), [file 2])
def checkKits (sealed : K.Kit → Sealed) (proof : K.Kit → Bytes) : Check Unit := K.forAll fun kit => checkOnce (K.modes kit).model (K.modes kit).randomString 0 (sealed kit) (proof kit)
/-- Each twin passes. Its check includes that of the root's one-time file. -/
def checkTwins (told : Told K) (shown : Shown K) : DeterministicOracleAlgorithm Bool := do
  let said ← (List.finRange (K.last + 1)).mapM fun kit => R.compares kit told.1.1 (told.2 kit).1 (R.given told shown kit)
  pure (said.all id)
/-- **Step 5 for the model.** -/
def verifyModel (told : Told K) (shown : Shown K) : OracleAlgorithm 256 Bool :=
  (decides (checkKits told.2 shown.2)).bind fun kits => (R.checkTwins told shown).asExperimentStep.toCommitAndProve.bind fun twins => .pure (kits && twins)

/-! ## The provider -/

/-- That of the kits, at weights that it picks for the rows, and the maker of root and twins. Neither sees a safeguard. -/
structure Provider where
  kits : K.Provider
  weights : R.Rows → K.Model
  names : K.Model → kits.Randomness → K.Kit → DeterministicOracleAlgorithm Bytes
  files : R.Rows → kits.Randomness → RandomizedOracleAlgorithm (R.Coins × R.Files)
/-- The root's head and the twins, from the files and the names of the kits' copies. -/
def laid (files : R.Files) (names : K.Kit → Bytes) : Sealed × Twins K := let root := R.posted files
  ((root.1, root.2.1.take R.head), (root.2.1.drop R.head, root.2.2), fun kit => (names kit, R.made files kit))
variable {R} (provider : R.Provider) {Key : Type}
section
variable (key : Key → K.Place × ℕ)
/-- **The argument whose verifier holds the index.** Openings and extractor of the model read the root's digest alone. -/
def argument : Argument 256 Key R.Rows K.Safeguards Request := let A := Kits.argument provider.kits key
  { A with
    Commitment := Told K
    CommitProof := Shown K
    ModelState := R.Coins × A.ModelState
    ModelCoins := R.Coins
    commitModel := fun _ rows => (A.commitModel () (provider.weights rows)).bind fun out => ruled do
      let names ← each fun kit => (provider.names out.2.2.1 out.2.2.2 kit).asExperimentStep
      let made ← provider.files rows out.2.2.2
      let root := R.laid made.2 names
      pure ((root.1, out.1), (root.2, out.2.1), made.1, out.2.2)
    commitSafeguards := fun _ st safeguards => (A.commitSafeguards () st.2 safeguards).bind fun out => .pure ((noRoot, out.1), (noTwins, out.2.1), out.2.2)
    opensModel := fun _ told rows coins => (R.commit rows coins).asExperimentStep.toCommitAndProve.bind fun made => .pure (made = told.1.1)
    opensSafeguards := fun _ told => A.opensSafeguards () told.2
    modelCoins := Prod.fst
    verifyModel := fun _ => R.verifyModel
    verifySafeguards := fun _ told shown => A.verifySafeguards () told.2 shown.2
    verify := fun vk model safeguard => A.verify vk model.2 safeguard.2 }
/-- Links are those of the kits. The root has none. -/
def linking : Linking (argument provider key) := let L := Kits.linking provider.kits key
  { Link := L.Link
    LinkProof := L.LinkProof
    renew := L.renew
    verifyLink := fun ck model safeguard => L.verifyLink ck model.2 safeguard.2
    verifyOn := fun vk model safeguard => L.verifyOn vk model.2 safeguard.2 }
abbrev Inner (R : K.Root) := ServiceSimulator (K.wholeFace.also R.Files) (Option (List Bool × List ℕ)) (Option (List ℕ))
/-- The same without root and twins. -/
def Inner.without (inner : R.Inner) : K.Inner := { inner with start := fun count => (inner.start count).map fun (c, published, state) => (c, published.1, state) }
/-- **The simulator** is that of the kits, on a service that also shows root and twins at its start. -/
def simulator (inner : R.Inner) (count : ℕ) : (linking provider key).Simulator Unit := let S := Kits.simulator provider.kits key inner.without count
  { State := S.State
    start := (inner.start count).map fun (_, published, state) => let one kit := (published.1 kit).2.headD CodeToy.Argument.noFiles
      let model kit := cut (headLength (K.modes kit).model) ((published.1 kit).1, (one kit).weights); let safeguard kit := cut (headLength (K.part kit)) ((one kit).safeguardCommitment, (one kit).safeguardWeights)
      let root := R.laid published.2 fun kit => (one kit).names
      some (((((), ()), fun name => (key name, key name)), ((root.1, (model · |>.1)), root.2, (model · |>.2)), (noRoot, (safeguard · |>.1)), noTwins, (safeguard · |>.2)), state, [], 0)
    answer := S.answer
    prove := S.prove
    renew := S.renew }
end

/-! ## Under keys -/

variable (X : K.Seals) (key : Key → X.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag))
/-- As Seals.argumentBy, over the argument above. -/
def sealedBy (rule : HashRule) : Argument 256 Key R.Rows K.Safeguards Request := let A := argument provider (X.names key)
  { A with
    ProverKey := (X.Place × ℕ) × Paths.Indexed X.Tag
    VerifierKey := (X.Place × ℕ) × X.Tag × Bytes
    ModelState := (K.Kit → Sealed) × A.ModelState
    State := Seals.Heads K × A.State
    index := (Indexed.reading rule index).bind fun made => .pure (some (((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)))
    commitModel := fun _ model => (A.commitModel () model).bind fun out => .pure (out.1, out.2.1, out.1.2, out.2.2)
    commitSafeguards := fun _ st safeguards => (A.commitSafeguards () st.2 safeguards).bind fun out => .pure (out.1, out.2.1, (st.1, out.1.2), out.2.2)
    modelCoins := fun st => A.modelCoins st.2
    safeguardsCoins := fun st => A.safeguardsCoins st.2
    prove := fun pk st request => (A.prove (⟨pk.1.1.1, X.place _ (pk.1.1.2, pk.2.tag)⟩, pk.1.2) st.2 request).bind fun out =>
      (Indexed.reading rule (X.pasted pk.1.1 pk.2 st.1 out.1)).bind fun proof => .pure (proof, st.1, out.2)
    verify := fun vk model safeguard request proof => decides (X.checkAt vk model.2 safeguard.2 request proof) }
def sealedLinkingBy (rule : HashRule) : Linking (sealedBy provider X key index rule) := let L := linking provider (X.names key)
  { Link := K.Kit → Bytes × Bytes
    LinkProof := K.Kit → Bytes × Bytes
    renew := fun _ st => (L.renew ((), ()) st.2).bind fun out => .pure (out.1, out.2.1, Seals.onLink st.1 out.1, out.2.2)
    verifyLink := L.verifyLink
    verifyOn := fun vk model safeguard link request proof => let now := Seals.onLink (model.2, safeguard.2) link; decides (X.checkAt vk now.1 now.2 request proof) }
/-- **The argument under keys, and its links.** -/
abbrev sealed := sealedBy provider X key index endRule
abbrev sealedLinking := sealedLinkingBy provider X key index endRule
/-- It reads the root's digest, the safeguards' digests, and the queries of indexer and committer. -/
def extractor (rows : Commitment → QueryLog → Option R.Rows) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) :
    CommitAndProve.Preprocessing.Extractor (sealed provider X key index) := ⟨fun _ told => rows told.1.1, fun _ told => safeguards fun master => (told.2 (K.keeper master)).1⟩
open CommitAndProve.Preprocessing.Wrap (on) in
/-- As Seals.simulator. -/
def sealedSimulator {rule} (S : (linking provider (X.names key)).Simulator Unit) : (sealedLinkingBy provider X key index rule).Simulator Unit where
  State := (Key → Paths.Indexed X.Tag) × Seals.Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1.2, files.2.1.2), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, request) _ => (S.prove st ((name, (made name).tag), request) ()).bind fun out =>
    (on S.answer (X.pasted (key name).1 (made name) heads out.1) out.2).map fun (proof, _, st) => (proof, made, heads, st)
  renew := fun (made, heads, st) => (S.renew st).map fun out => (out.1, made, Seals.onLink heads out.1.1, out.2)

/-! ## What the proofs take from a line-up -/

variable {Drawn : Type} (budget : K.Kit → LinkBudget) (draw : RandomizedOracleAlgorithm Drawn)
  (outset : ∀ model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × ((provider.kits.service model safeguards kit).within (budget kit)).State))
  (more : ∀ rows safeguards, (provider.kits.whole budget draw outset (provider.weights rows) safeguards).State → RandomizedOracleAlgorithm R.Files)
/-- The services of the kits as one, which also shows root and twins at its start. -/
def Provider.whole (rows : R.Rows) (safeguards : K.Safeguards) : Service (K.wholeFace.also R.Files) :=
  (provider.kits.whole budget draw outset (provider.weights rows) safeguards).also (more rows safeguards)
/-- Its start is the releases, the names and the files, on one draw. -/
def Starts : Prop := ∀ rows safeguards hash, let model := provider.weights rows
  ((provider.whole budget draw outset more rows safeguards).start.run hash).map (fun (_, published, state) => let one kit := (published.1 kit).2.headD CodeToy.Argument.noFiles
    (fun kit => ((published.1 kit).1, (one kit).weights), fun kit => (one kit).names, published.2, fun kit => ((one kit).safeguardCommitment, (one kit).safeguardWeights), state)) =
  (provider.kits.sample.run hash).bind fun randomness => ((provider.files rows randomness).run hash).map fun made =>
    (fun kit => (provider.kits.releaseModel model randomness kit).evaluate hash, fun kit => (provider.names model randomness kit).evaluate hash, made.2,
      fun kit => (provider.kits.releaseSafeguard model safeguards randomness kit).evaluate hash, fun kit => ([], provider.kits.begin model safeguards randomness kit), [])
end Root
end KL.Keyed.Kits
