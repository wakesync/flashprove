-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGKitsSteps.lean: links by kit over the arguments of KL/KeyedKitsSystem, KL/KeyedKitsIndexed and KL/KeyedOnceKitsIndexed. A link renews the two copies of one kit. Definitions. -/
import KL.KeyedGByKey
import KL.KeyedOnceKitsIndexed
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing (Argument Linking LinkingByKey NamedByKey)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
namespace Kits
variable {K : Kits} (provider : K.Provider) {Key : Type}
section
variable (key : Key → K.Place × ℕ)
/-- **Links.** One kit renews both of its copies, under the next of its own numbers. -/
def byKit : LinkingByKey (argument provider key) K.Kit where
  Link := Bytes × Bytes
  LinkProof := Bytes × Bytes
  renew _ kit earlier st := ruled do
    let (files, state) ← (provider.service st.model st.safeguards kit).link (st.state kit) (earlier + 1)
    let link := linkOf (K.modes kit) (K.part kit) files
    pure (link.1, link.2, { st with state := Function.update st.state kit state })
  verifyLink _ kit model safeguard link proof := decides do
    checkOnce ((K.modes kit).model.via (K.modes kit).modelLink) (K.modes kit).randomString 1 ((model kit).1, link.1) proof.1
    checkOnce ((K.part kit).via (K.modes kit).safeguardLink) (K.modes kit).randomString 1 ((safeguard kit).1, link.2) proof.2
  verifyOn named model safeguard link := (linking provider key).verifyOn named model safeguard fun _ => link
/-- **The simulator** of KL/KeyedKitsSystem; a link is one turn of the whole service. -/
def simulatorByKit (inner : K.Inner) (count : ℕ) : (byKit provider key).Simulator Unit :=
  { (simulator provider key inner count).toSimulator with
    renew := fun kit (state, log, turns) => (inner.batch state ⟨kit, none⟩ [] none).map fun (file, _, state) => (linkOf (K.modes kit) (K.part kit) ((file.bind Sum.getRight?).getD []), state, log, turns + 1) }
end
namespace Seals
variable (X : K.Seals) (key : Key → X.Place × ℕ) (index : Det (Key → Paths.Indexed X.Tag))
/-- The heads in use, after a link of this kit. -/
def onLinkAt (heads : Heads K) (kit : K.Kit) (link : Bytes × Bytes) : Heads K := (Function.update heads.1 kit ((heads.1 kit).1, link.1), Function.update heads.2 kit ((heads.2 kit).1, link.2))
/-- Links are those of Kits.byKit. They read no index. -/
def byKit (rule : HashRule) : LinkingByKey (X.argumentBy provider key index rule) K.Kit := let L := Kits.byKit provider (X.names key)
  { Link := Bytes × Bytes
    LinkProof := Bytes × Bytes
    renew := fun _ kit earlier st => (L.renew ((), ()) kit earlier st.2).bind fun out => .pure (out.1, out.2.1, onLinkAt st.1 kit out.1, out.2.2)
    verifyLink := L.verifyLink
    verifyOn := fun vk model safeguard link => (X.linkingBy provider key index rule).verifyOn vk model safeguard fun _ => link }
open CommitAndProve.Preprocessing.Wrap (on) in
/-- As Seals.simulator. -/
def simulatorByKit {rule} (S : (Kits.byKit provider (X.names key)).Simulator Unit) : (X.byKit provider key index rule).Simulator Unit where
  State := (Key → Paths.Indexed X.Tag) × Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, request) _ => (S.prove st ((name, (made name).tag), request) ()).bind fun out =>
    (on S.answer (X.pasted (key name).1 (made name) heads out.1) out.2).map fun (proof, _, st) => (proof, made, heads, st)
  renew := fun kit (made, heads, st) => (S.renew kit st).map fun out => (out.1, made, onLinkAt heads kit out.1.1, out.2)
end Seals
end Kits
namespace CommitKeys
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} (O : CommitKeys L) (M : LinkingByKey A Group)
  (check : O.ModelKey × O.SafeguardsKey → Group → A.Commitment → A.Commitment → M.Link → M.LinkProof → Check Unit)
/-- **Links** are made as before and checked under the commit keys. -/
def byKey : LinkingByKey O.argument Group :=
  { M with renew := fun keys => M.renew (keys.1.1, keys.2.1), verifyLink := fun keys group c c' link proof => decides (check (keys.1.2, keys.2.2) group c c' link proof) }
open CommitAndProve.Preprocessing.Wrap (on) in
variable {M} in
/-- As CommitKeys.simulator. -/
def simulatorByKey (S : M.Simulator Shown) : (O.byKey M check).Simulator Shown :=
  { S with start := S.start.bind fun started => started.elim (.pure none) fun a => (on S.answer (O.opening a.1) a.2).map fun r => some (r.1, r.2.2) }
end CommitKeys
namespace Kits.Outers
variable {K : Kits} (Y : K.Outers) (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : Det (Key → Paths.Indexed Y.Tag))
/-- The check of one kit's link. It hashes the first bytes of that kit's keys and opens no index. -/
def checkLinkAt (keys : Y.CommitKey × Y.CommitKey) (kit : K.Kit) (model safeguard : K.Kit → Sealed) (link proof : Bytes × Bytes) : Check Unit :=
  Once.checkLinks (K.part kit) ((keys.1 kit).1, (keys.2 kit).1) (model kit) (safeguard kit) link proof
/-- The argument and extractor of Outers.named, with links by kit. -/
def namedByKit (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : K.Inner) (count : ℕ) :
    NamedByKey 256 Key K.Model K.Safeguards Request Unit K.Kit := let P := Y.serving provider; let O := Y.ahead provider key index
  ⟨O.argument, O.byKey (Y.seals.byKit P key index endRule) Y.checkLinkAt, O.extractor (Y.seals.extractor P key index model safeguards),
    O.simulatorByKey Y.checkLinkAt (Y.seals.simulatorByKit P key index (Kits.simulatorByKit P _ inner count))⟩
end Kits.Outers
end KL.Keyed
