-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchKits.lean: batches over the steps of KL/KeyedGOwnByKit: kits on common commitments, digests, a verifier of one kit's files, links by kit. Score and bits stand in the request. No line-up is named. Definitions.
The keys below hold a number, here 0; steps 6 and 7 put the request's score in its place. -/
import KL.ArchBatchSystem
import KL.KeyedGOwnByKit
import KL.KeyedGRunKits
noncomputable section
namespace KL.Keyed.InBatches.Kits
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm BatchOf)
open CommitAndProve.Preprocessing (Argument Linking LinkingByKey Batching BatchedByKey)
open CommitAndProve.Preprocessing.Wrap (on)
open Keyed.Kits (Seals Outers)
open scoped ENNReal Classical
local notation "Det" => DeterministicOracleAlgorithm
abbrev zero {Key Place : Type} (key : Key → Place) (name : Key) : Place × ℕ := (key name, 0)
variable {K : Keyed.Kits} {Key : Type}

/-! ## The verifier holds the index -/

section
variable (provider : K.Provider) (key : Key → K.Place)
def direct : Argument 256 Key K.Model K.Safeguards Asked := let A := Keyed.Kits.argument provider (zero key)
  { A with
    prove := fun pk st asked => A.prove (pk.1, asked.score) st asked.request
    verify := fun vk model safeguard asked => A.verify (vk.1, asked.score) model safeguard asked.request }
def directLinks : LinkingByKey (direct provider key) K.Kit := let L := Keyed.Kits.byKit provider (zero key)
  { L with verifyOn := fun vk model safeguard link asked => L.verifyOn (vk.1, asked.score) model safeguard link asked.request }
/-- **Step 6 for a batch**, at the kit of the key. -/
def directBatches : Batching (direct provider key) where
  Shared := Shared
  Own := Own
  prove pk st requests := let kit := pk.1.1; ruled do
    let service := provider.service st.model st.safeguards kit
    let (file, package, state) ← service.batch (st.state kit) pk.1.2 (requests.map Asked.client)
    let (bits, state) ← service.part state (st.batches kit) ()
    pure ((sharedOf file.1, ownAt requests package bits), { st with state := Function.update st.state kit state, batches := Function.update st.batches kit (st.batches kit + 1) })
  proof := proofFor
  place := placeOf
/-- **The simulator** runs that of the whole service on the marked requests. It repeats its first answer to a repeated query. -/
def directSimulator (inner : K.BySlot) (count : ℕ) : ((directBatches provider key).linkingByKey (directLinks provider key)).Simulator Unit where
  State := inner.State × QueryLog × ℕ
  start := (inner.start count).map fun (_, published, state) => let one kit := (published kit).2.headD CodeToy.Argument.noFiles
    let model kit := cut (headLength (K.modes kit).model) ((published kit).1, (one kit).weights); let safeguard kit := cut (headLength (K.part kit)) ((one kit).safeguardCommitment, (one kit).safeguardWeights)
    some (((((), ()), fun name => (zero key name, zero key name)), ((model · |>.1), (model · |>.2)), (safeguard · |>.1), (safeguard · |>.2)), state, [], 0)
  answer := fun (state, log, turn) input => (inner.query state input).map fun (answer, state) =>
    let answer := (ProofService.firstAnswer log input).getD answer
    (answer, state, log ++ [(input, answer)], turn)
  prove := fun (state, log, turn) (name, batch) _ => let marked := BatchOf.marked batch
    (inner.batch state ⟨(key name).1, some (key name).2⟩ (marked.map (·.1.client)) (some (marked.map fun _ => true, marked.map (·.2)))).bind fun (file, package, state) =>
      (openEach (fun state place bits => inner.part state turn (some place) (some bits)) marked state).map fun (bits, state) =>
        ((sharedOf ((file.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)), bits.zipIdx.map fun one => (((package one.2).bind (·.2)).getD [], one.1)), state, log, turn + 1)
  renew := fun kit (state, log, turn) => (inner.batch state ⟨kit, none⟩ [] none).map fun (file, _, state) => (linkOf (K.modes kit) (K.part kit) ((file.bind Sum.getRight?).getD []), state, log, turn + 1)
end

/-! ## The indexer commits to the index of each room -/

section
variable (X : K.Seals) (provider : K.Provider) (key : Key → X.Place) (index : Det (Key → Paths.Indexed X.Tag)) (rule : HashRule)
abbrev tagged (name : Key × X.Tag) : K.Place := ⟨(key name.1).1, X.place _ ((key name.1).2, name.2)⟩
def sealed : Argument 256 Key K.Model K.Safeguards Asked := let A := X.argumentBy provider (zero key) index rule
  { A with
    prove := fun pk st asked => A.prove ((pk.1.1, asked.score), pk.2) st asked.request
    verify := fun vk model safeguard asked => A.verify ((vk.1.1, asked.score), vk.2) model safeguard asked.request }
def sealedLinks : LinkingByKey (sealed X provider key index rule) K.Kit := let L := X.byKit provider (zero key) index rule
  { L with verifyOn := fun vk model safeguard link asked => L.verifyOn ((vk.1.1, asked.score), vk.2) model safeguard link asked.request }
/-- The openings of the index go into the shared part. -/
def pasted (place : X.Place) (made : Paths.Indexed X.Tag) (heads : Seals.Heads K) (shared : Shared) : Det Shared :=
  InBatches.pasted (X.sealing place.1) (K.part place.1) place.2 made (heads.1 place.1) (heads.2 place.1) shared
def sealedBatches : Batching (sealed X provider key index rule) where
  Shared := Shared
  Own := Own
  prove pk st requests := ((directBatches provider (tagged X key)).prove (⟨pk.1.1.1, X.place _ (pk.1.1.2, pk.2.tag)⟩, 0) st.2 requests).bind fun out =>
    (Indexed.reading rule (pasted X pk.1.1 pk.2 st.1 out.1.1)).bind fun shared => .pure ((shared, out.1.2), st.1, out.2)
  proof := proofFor
  place := placeOf
variable {rule} in
def sealedSimulator (S : ((directBatches provider (tagged X key)).linkingByKey (directLinks provider (tagged X key))).Simulator Unit) :
    ((sealedBatches X provider key index rule).linkingByKey (sealedLinks X provider key index rule)).Simulator Unit where
  State := (Key → Paths.Indexed X.Tag) × Seals.Heads K × S.State
  start := S.start.bind fun started => started.elim (.pure none) fun ((_, files), st) => (on S.answer index st).map fun (made, _, st) =>
    some (((((), ()), fun name => ((zero key name, made name), zero key name, (made name).tag, (made name).sealed)), files), made, (files.1.1, files.2.1), st)
  answer := fun (made, heads, st) input => (S.answer st input).map fun out => (out.1, made, heads, out.2)
  prove := fun (made, heads, st) (name, batch) _ => (S.prove st ((name, (made name).tag), batch) ()).bind fun out =>
    (on S.answer (pasted X (key name) (made name) heads out.1.1) out.2).map fun (shared, _, st) => ((shared, out.1.2), made, heads, st)
  renew := fun kit (made, heads, st) => (S.renew kit st).map fun out => (out.1, made, Seals.onLinkAt heads kit out.1.1, out.2)
end

/-! ## A key for each commitment, and digests -/

variable (Y : K.Outers) (provider : Y.Made → K.Provider) (key : Key → Y.seals.Place) (index : Det (Key → Paths.Indexed Y.Tag))
abbrev belowBatches := sealedBatches Y.seals (Y.serving provider) key index endRule
/-- The commit keys of Outers.ahead, over batches. Links of all kits at once aren't made. -/
def ahead : CommitKeys (A := (belowBatches Y provider key index).argument) ⟨Unit, Unit, fun _ st => .pure ((), (), st), fun _ _ _ _ _ => .pure false, fun _ _ _ _ _ _ => .pure false⟩ := let O := Y.ahead provider (zero key) index
  ⟨O.ModelKey, O.SafeguardsKey, O.index, O.pasteModel, O.pasteSafeguards, O.checkModel, O.checkSafeguards, fun _ _ _ _ _ => failure⟩
abbrev aheadLinks := (ahead Y provider key index).byKey ((belowBatches Y provider key index).linkingByKey (sealedLinks Y.seals _ key index endRule)) Y.checkLinkAt
def aheadSimulator (inner : K.BySlot) (count : ℕ) : (aheadLinks Y provider key index).Simulator Unit :=
  (ahead Y provider key index).simulatorByKey Y.checkLinkAt (sealedSimulator Y.seals _ key index (directSimulator _ _ inner count))
/-- **The argument**: that of Outers.Own, with the score from the request. -/
def own : Argument 256 Key K.Model K.Safeguards Asked := let A := Outers.Own.argument Y provider (zero key) index
  { A with
    prove := fun pk st asked => A.prove ((pk.1.1, asked.score), pk.2) st asked.request
    verify := fun vk c c' asked => A.verify ⟨((vk.1.1.1, asked.score), vk.1.2), vk.2⟩ c c' asked.request }
def ownLinks : LinkingByKey (own Y provider key index) K.Kit := let L := Outers.Own.byKit Y provider (zero key) index
  { L with verifyOn := fun vk c c' link asked => L.verifyOn ⟨((vk.1.1.1, asked.score), vk.1.2), vk.2⟩ c c' link asked.request }
/-- **Batches.** The shared part also holds the one-time files of the key's kit. -/
def ownBatches : Batching (own Y provider key index) where
  Shared := (Bytes × Bytes) × Shared
  Own := Own
  prove pk st requests := ((belowBatches Y provider key index).prove pk st.2 requests).bind fun out => .pure ((((st.1.1 pk.1.1.1, st.1.2 pk.1.1.1), out.1.1), out.1.2), st.1, out.2)
  proof shared mine := (shared.1, proofFor shared.2 mine)
  place := placeOf
open KL.Keyed.Kits.Outers.Own in
def ownSimulator (S : (aheadLinks Y provider key index).Simulator Unit) : ((ownBatches Y provider key index).linkingByKey (ownLinks Y provider key index)).Simulator Unit where
  State := (Files K × Files K) × S.State
  start := S.start.map (Option.map fun ((below, (c, π), c', π'), st) => let files := (Outers.Own.joined (K := K) c π, Outers.Own.joined (K := K) c' π')
    ((keys Y provider (zero key) index below, ([(c 0).1], (some <| files.1 ·)), .ofFn fun master => (c' (K.keeper master)).1, (some <| files.2 ·)), files, st))
  answer := fun (files, st) input => (S.answer st input).map fun out => (out.1, files, out.2)
  prove := fun (files, st) x shown => (S.prove st x shown).map fun out => let kit := (key x.1).1; ((((files.1 kit, files.2 kit), out.1.1), out.1.2), files, out.2)
  renew := fun kit (files, st) => (S.renew kit st).map fun out => (out.1, files, out.2)
/-- **The argument with links by kit and batches, extractor and simulator.** -/
def batched (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : K.BySlot) (count : ℕ) :
    BatchedByKey 256 Key K.Model K.Safeguards Asked Unit K.Kit := let E := Outers.Own.extractor Y provider (zero key) index model safeguards
  ⟨own Y provider key index, ownLinks Y provider key index, ownBatches Y provider key index, ⟨E.model, E.safeguards⟩, ownSimulator Y provider key index (aheadSimulator Y provider key index inner count)⟩
end KL.Keyed.InBatches.Kits
