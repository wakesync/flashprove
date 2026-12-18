-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootByKit.lean: links by kit under a pinned root, over the arguments of KL/KeyedRootSystem, KeyedOnceRootSystem and KeyedGRootSystem, which stay as they are. After KL/KeyedGKitsSteps. Definitions. -/
import KL.KeyedGKitsSteps
import KL.KeyedGRootSystem
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing (Argument Linking LinkingByKey NamedByKey)
open scoped ENNReal Classical
namespace Pins
variable {Key Model Safeguards Request Shown Group : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} (P : Pins L) (M : LinkingByKey A Group) (read : M.Link × M.LinkProof → P.Link)
/-- **Links** are made as below. They aren't checked apart: step 7 checks the link that a proof stands on. -/
def byKey : LinkingByKey P.argument Group where
  Link := M.Link × M.LinkProof
  LinkProof := Unit
  renew keys group earlier st := (M.renew keys group earlier st.2).bind fun out => .pure ((out.1, out.2.1), (), st.1, out.2.2)
  verifyLink _ _ _ _ _ _ := .pure true
  verifyOn key model safeguards link request proof := decides (P.check key model safeguards proof.1 (some (read link)) request proof.2)
variable {M} in
/-- As Pins.simulator. -/
def simulatorByKey (S : M.Simulator Shown) : (P.byKey M read).Simulator Shown where
  State := A.Published × S.State
  start := S.start.map (Option.map fun a => ((P.keys a.1.1, P.published a.1.2), a.1.2, a.2))
  answer st input := (S.answer st.2 input).map fun out => (out.1, st.1, out.2)
  prove st x shown := (S.prove st.2 x shown).map fun out => ((P.brought x.1 st.1, out.1), st.1, out.2)
  renew group st := (S.renew group st.2).map fun out => ((out.1, ()), st.1, out.2)
end Pins
namespace Kits.Root
variable {K : Kits} {R : K.Root} {Key : Type}
section
variable (provider : R.Provider)
/-- Links are those of Kits.byKit. The root has none. -/
def byKit (key : Key → K.Place × ℕ) : LinkingByKey (argument provider key) K.Kit := let L := Kits.byKit provider.kits key
  { Link := Bytes × Bytes
    LinkProof := Bytes × Bytes
    renew := L.renew
    verifyLink := fun ck kit model safeguard => L.verifyLink ck kit model.2 safeguard.2
    verifyOn := fun vk model safeguard => L.verifyOn vk model.2 safeguard.2 }
variable (X : K.Seals) (key : Key → X.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag))
def sealedByKit (rule : HashRule) : LinkingByKey (sealedBy provider X key index rule) K.Kit := let L := byKit provider (X.names key)
  { Link := Bytes × Bytes
    LinkProof := Bytes × Bytes
    renew := fun _ kit earlier st => (L.renew ((), ()) kit earlier st.2).bind fun out => .pure (out.1, out.2.1, Seals.onLinkAt st.1 kit out.1, out.2.2)
    verifyLink := L.verifyLink
    verifyOn := fun vk model safeguard link => (sealedLinkingBy provider X key index rule).verifyOn vk model safeguard fun _ => link }
open CommitAndProve.Preprocessing.Wrap (on) in
/-- As sealedSimulator. -/
def simulatorByKit {rule} (S : (byKit provider (X.names key)).Simulator Unit) : (sealedByKit provider X key index rule).Simulator Unit where
  State := (Key → Paths.Indexed X.Tag) × Seals.Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((key name, made name), key name, (made name).tag, (made name).sealed)), files), made, (files.1.1.2, files.2.1.2), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, request) _ => (S.prove st ((name, (made name).tag), request) ()).bind fun out =>
    (on S.answer (X.pasted (key name).1 (made name) heads out.1) out.2).map fun (proof, _, st) => (proof, made, heads, st)
  renew := fun kit (made, heads, st) => (S.renew kit st).map fun out => (out.1, made, Seals.onLinkAt heads kit out.1.1, out.2)
end
variable {Y : K.Outers} (compare : Twinned Y) (P : R.Providers Y.Made) (key : Key → Y.seals.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag))
def checkLinkAt (keys : (Outers.Held K × (K.Kit → Y.Tag × Bytes)) × Outers.Held K) (kit : K.Kit) (model safeguard : Told K) (link proof : Bytes × Bytes) : Check Unit :=
  Once.checkLinks (K.part kit) (keys.1.1 kit, keys.2 kit) (model.2 kit) (safeguard.2 kit) link proof
abbrev onceByKit := (ahead compare P key index).byKey (sealedByKit (P.behind Y.make) Y.seals key index endRule) checkLinkAt
/-- The argument and extractor of namedPinned, with links by kit, over a simulator for keys that name tags. -/
def pinnedByKit (rows : Commitment → QueryLog → Option R.Rows) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (S : (byKit (P.behind Y.make) (Y.seals.names key)).Simulator Unit) :
    NamedByKey 256 Key R.Rows K.Safeguards Request Unit K.Kit := let O := pins compare P key index
  ⟨O.argument, O.byKey (onceByKit compare P key index) id, ⟨fun _ root => rows (Outers.Own.modelDigest root), fun _ masters => safeguards (Outers.Own.masterDigest masters)⟩,
    O.simulatorByKey (M := onceByKit compare P key index) id ((ahead compare P key index).simulatorByKey checkLinkAt (simulatorByKit _ Y.seals key index S))⟩
end Kits.Root
end KL.Keyed
