-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKitsKeys.lean: the batches of KL/ArchBatchKits for a prover with one state for all kits, and draws from keys that the kits share. Keys, verifiers, extractor and simulator stay. After KL/KeyedGRunKitsKeys. Definitions. -/
import KL.ArchBatchKits
import KL.KeyedGRunKitsKeysOwn
noncomputable section
namespace KL.Keyed.InBatches.Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm BatchOf)
open CommitAndProve.Preprocessing (Argument Linking LinkingByKey Batching BatchedByKey)
open Keyed.Kits (Seals Outers)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
/-- The prover's steps, with one for a batch. -/
structure Steps (K : Keyed.Kits) extends K.Steps where
  batch : K.Place → State → List Asked → OracleAlgorithm 256 ((Shared × (ℕ → Own)) × State)
namespace Steps
variable {K : Keyed.Kits} {Key : Type} (T : Steps K)
section
variable (P : K.Provider) (key : Key → K.Place)
def direct : Argument 256 Key K.Model K.Safeguards Asked := let A := T.toSteps.argument P (zero key)
  { A with
    prove := fun pk st asked => A.prove (pk.1, asked.score) st asked.request
    verify := fun vk model safeguard asked => A.verify (vk.1, asked.score) model safeguard asked.request }
def directLinks : LinkingByKey (T.direct P key) K.Kit := let L := T.toSteps.byKit P (zero key)
  { L with verifyOn := fun vk model safeguard link asked => L.verifyOn (vk.1, asked.score) model safeguard link asked.request }
def directBatches : Batching (T.direct P key) := ⟨Shared, Own, (T.batch ·.1), proofFor, placeOf⟩
variable {P key} in
def under (S : ((Kits.directBatches P key).linkingByKey (Kits.directLinks P key)).Simulator Unit) : ((T.directBatches P key).linkingByKey (T.directLinks P key)).Simulator Unit := ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
end
section
variable (X : K.Seals) (P : K.Provider) (key : Key → X.Place) (index : Det (Key → Paths.Indexed X.Tag)) (rule : HashRule)
def sealed : Argument 256 Key K.Model K.Safeguards Asked := let A := T.toSteps.sealed X P (zero key) index rule
  { A with
    prove := fun pk st asked => A.prove ((pk.1.1, asked.score), pk.2) st asked.request
    verify := fun vk model safeguard asked => A.verify ((vk.1.1, asked.score), vk.2) model safeguard asked.request }
def sealedLinks : LinkingByKey (T.sealed X P key index rule) K.Kit := let L := T.toSteps.sealedByKit X P (zero key) index rule
  { L with verifyOn := fun vk model safeguard link asked => L.verifyOn ((vk.1.1, asked.score), vk.2) model safeguard link asked.request }
def sealedBatches : Batching (T.sealed X P key index rule) where
  Shared := Shared
  Own := Own
  prove pk st requests := (T.batch ⟨pk.1.1.1, X.place _ (pk.1.1.2, pk.2.tag)⟩ st.2 requests).bind fun out =>
    (Indexed.reading rule (pasted X pk.1.1 pk.2 st.1 out.1.1)).bind fun shared => .pure ((shared, out.1.2), st.1, out.2)
  proof := proofFor
  place := placeOf
variable {X P key index rule} in
def atop {rule'} (S : ((Kits.sealedBatches X P key index rule').linkingByKey (Kits.sealedLinks X P key index rule')).Simulator Unit) :
    ((T.sealedBatches X P key index rule).linkingByKey (T.sealedLinks X P key index rule)).Simulator Unit := ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
end
variable (Y : K.Outers) (provider : Y.Made → K.Provider) (key : Key → Y.seals.Place) (index : Det (Key → Paths.Indexed Y.Tag))
abbrev belowBatches := T.sealedBatches Y.seals (Y.serving provider) key index endRule
def ahead : CommitKeys (A := (T.belowBatches Y provider key index).argument) ⟨Unit, Unit, fun _ st => .pure ((), (), st), fun _ _ _ _ _ => .pure false, fun _ _ _ _ _ _ => .pure false⟩ := let O := Y.ahead provider (zero key) index
  ⟨O.ModelKey, O.SafeguardsKey, O.index, O.pasteModel, O.pasteSafeguards, O.checkModel, O.checkSafeguards, fun _ _ _ _ _ => failure⟩
abbrev aheadLinks := (T.ahead Y provider key index).byKey ((T.belowBatches Y provider key index).linkingByKey (T.sealedLinks Y.seals _ key index endRule)) Y.checkLinkAt
def own : Argument 256 Key K.Model K.Safeguards Asked := let A := T.toSteps.own Y provider (zero key) index
  { A with
    prove := fun pk st asked => A.prove ((pk.1.1, asked.score), pk.2) st asked.request
    verify := fun vk c c' asked => A.verify ⟨((vk.1.1.1, asked.score), vk.1.2), vk.2⟩ c c' asked.request }
def ownLinks : LinkingByKey (T.own Y provider key index) K.Kit := let L := T.toSteps.ownByKit Y provider (zero key) index
  { L with verifyOn := fun vk c c' link asked => L.verifyOn ⟨((vk.1.1.1, asked.score), vk.1.2), vk.2⟩ c c' link asked.request }
def ownBatches : Batching (T.own Y provider key index) where
  Shared := (Bytes × Bytes) × Shared
  Own := Own
  prove pk st requests := ((T.belowBatches Y provider key index).prove pk st.2 requests).bind fun out => .pure ((((st.1.1 pk.1.1.1, st.1.2 pk.1.1.1), out.1.1), out.1.2), st.1, out.2)
  proof shared mine := (shared.1, proofFor shared.2 mine)
  place := placeOf
section
variable {T Y provider key index}
def back (S : (T.aheadLinks Y provider key index).Simulator Unit) : (Kits.aheadLinks Y provider key index).Simulator Unit := ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
def onDigests (S : (T.aheadLinks Y provider key index).Simulator Unit) : ((T.ownBatches Y provider key index).linkingByKey (T.ownLinks Y provider key index)).Simulator Unit := let S := ownSimulator Y provider key index (back S)
  ⟨⟨S.State, S.start, S.answer, S.prove⟩, S.renew⟩
end
def aheadSimulator (inner : K.BySlot) (count : ℕ) : (T.aheadLinks Y provider key index).Simulator Unit :=
  (T.ahead Y provider key index).simulatorByKey Y.checkLinkAt (T.atop (sealedSimulator (rule := endRule) Y.seals _ key index (directSimulator _ _ inner count)))
/-- **Kits.batched**, whose prover takes these steps. -/
def batched (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : K.BySlot) (count : ℕ) :
    BatchedByKey 256 Key K.Model K.Safeguards Asked Unit K.Kit := let E := Outers.Own.extractor Y provider (zero key) index model safeguards
  ⟨T.own Y provider key index, T.ownLinks Y provider key index, T.ownBatches Y provider key index, ⟨E.model, E.safeguards⟩, onDigests (T.aheadSimulator Y provider key index inner count)⟩
/-- **All draws of commitments, batches and links, in all kits, are hashed from one key schedule**, as in Kits.Steps.fromKeys. The batch is the one that is asked. -/
def fromKeys {X : Type} {count : ℕ} (first : Det X) (p : Fin (count + 1) → X → K.Provider) (keys : KeyPlan K.Turn) : Steps K :=
  { Keyed.Kits.Steps.fromKeys first p keys ⟨fun _ _ => 0, fun _ _ _ => 0⟩ fun _ _ _ alone _ => [alone] with
    batch := fun place ⟨x, i, st, held⟩ requests => let kit := place.1; let service := (p i x).service st.model st.safeguards kit; let batch := requests.map Asked.client
      ruled <| (keys.derivation.derive (service.batch (st.state kit) place.2 batch) held.1 (.call (.inl ((st.model, st.safeguards), ⟨kit, some place.2⟩, batch)) :: held.2)).bind fun y =>
        (service.part y.1.2.2 (st.batches kit) ()).bind fun z =>
          .done ((sharedOf y.1.1.1, ownAt requests y.1.2.1 z.1), ⟨x, i, { st with state := Function.update st.state kit z.2, batches := Function.update st.batches kit (st.batches kit + 1) }, y.2⟩) }
end Steps
end KL.Keyed.InBatches.Kits
