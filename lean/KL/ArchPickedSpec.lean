-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchPickedSpec.lean: what the bytes that pass the test of step 2 tell of the spec, where step 2 hashes by the oracle (KL/ArchPickedAll).
Limits. Digests inside the texts stay fixed. The keys hold none of it. -/
import KL.ArchPickedAll
import KL.ArchSpec
noncomputable section
namespace KL.Arch
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open Bridge.Tie (statedIn)
/-- Under this hash function the sealed frames name the model block and the constraints block without judges and a flag that reads them (KL/DslOuter), and the batch's program names the spec with the parameters at one of their keys. The test is the spec's decoding rule. -/
def SealsName (hash : Hash) (spec : Dsl.Files) (parameters : String) (files : PublicFiles) : Prop := let named (text : String) := Bridge.hex ((Compiler.hash (tagged 9 text.toUTF8.toList)).evaluate hash)
  ∃ read : Dsl.Inputs, (read.Prepared spec parameters ∧ read.key ∈ (read.parameters.field "keys").items) ∧
    ((∃ text, read.spec.modelAlone.text = .ok text ∧ statedIn (Says.modelFrame files.schedules files.layout) = named (Dsl.tag ++ text)) ∧
      ∃ text, read.own.guardText = .ok text ∧ statedIn files.schedules.guard.frame = named (Dsl.tag ++ text)) ∧
    (∃ text, Dsl.keyText read.spec read.parameters read.key = .ok text ∧ files.schedules.states = named text) ∧ ∀ prompt reply, prompt ≠ [] → (files.allows prompt ↔ read.Lists (Ends.request prompt reply))
theorem sealsName {x : Final.Picked} {pinned : Keyed.OneSetup.Pinned} {spec par hash} (states : pinned.States x.setup spec par) (said : x.statement = some pinned.statement) (tied : (Final.Once.tie x).evaluate hash = true) : SealsName hash spec par.text x.files := by
  obtain ⟨inputs, -, read, tie, -⟩ := Keyed.Top.Proof.overTheSpec x.setup states
  obtain ⟨⟨⟨d, a, -⟩, d', b, -⟩, c, -⟩ := framesNameTheDigests tie
  obtain ⟨e, -⟩ := Final.Proof.keyedText states.read; obtain ⟨_, _, r⟩ := Final.Proof.key tie
  have u : Dsl.modelText pinned.statement = Dsl.tag ++ d := by rw [Dsl.modelText_key r, a]; rfl
  have v : Dsl.guardText pinned.statement = Dsl.tag ++ d' := by rw [Dsl.guardText_key r, show inputs.spec.inner.guardText = _ from b]; rfl
  rw [e] at u v
  simp only [Final.Once.tie, Bridge.Tie.onceTie, Bridge.Tie.tie, Final.Picked.part, Final.Picked.modelPart, PublicFiles.part, PublicFiles.modelPart, said, Option.map_some, Option.toList_some, evaluate_bind, evaluate_pure, evaluate_mapM, Bool.and_eq_true, decide_eq_true_eq,
    List.map_cons, List.map_nil, List.forall_mem_singleton, List.flatten_cons, List.flatten_nil, List.append_nil] at tied
  obtain ⟨⟨⟨⟨-, g⟩, w, m⟩, -⟩, -⟩ := tied
  exact ⟨inputs, read, ⟨⟨d, a, u ▸ m⟩, d', b, v ▸ g⟩, ⟨_, c, w⟩, fun p o => allows_iff tie p o⟩
variable [Lifetime]
/-- **At the digests that step 2 gives and the indexer takes**, for one setup, rooms and kits. The relations are those of KL/ArchSpec. -/
theorem Picked.sealsNameTheSpec {asks copies : ℕ} (hash : Hash) :
    (∀ (sealer : KL.Picked.OneSetup.Sealer asks) pp, ∀ d ∈ ((KL.Picked.OneSetup.digests sealer pp).asExperimentStep.toCommitAndProve.run hash).support, KL.Picked.OneSetup.Takes pp d → SealsName hash pp.spec pp.par.text (pp.files.sealed d.1)) ∧
    (∀ (sealer : KL.Picked.Rooms.Sealer asks) pp, ∀ d ∈ ((KL.Picked.Rooms.digests sealer pp).asExperimentStep.toCommitAndProve.run hash).support, ∀ (takes : KL.Picked.Rooms.Takes pp d) room,
      SealsName hash pp.spec pp.par.text (takes.toAreRooms.rooms.sealed (d.1 takes.toAreRooms) room)) ∧
    ∀ (sealer : KL.Picked.Kits.Sealer asks) pp, ∀ d ∈ ((KL.Picked.Kits.digests copies sealer pp).asExperimentStep.toCommitAndProve.run hash).support, ∀ (takes : KL.Picked.Kits.Takes copies pp d) kit room,
      SealsName hash (pp.kit kit).spec (pp.kit kit).par.text ((takes.toAreKits.beside.sets kit).sealed ((d.1 takes.toAreKits).1 kit) room) :=
  ⟨fun _ _ _ m takes => sealsName (x := KL.Picked.OneSetup.picked takes.1.toPasses _) takes.1.toStates rfl (KL.Picked.OneSetup.Proof.tied takes m),
    fun _ _ _ m takes room => sealsName (x := KL.Picked.Rooms.picked takes.toPasses _ room) (takes.stated room) rfl (KL.Picked.Rooms.Proof.tied takes m room),
    fun _ _ _ m takes kit room => sealsName (x := (KL.Picked.Kits.pinned takes.toAreKits).picked _ kit room) ((takes.each kit).stated room) rfl (KL.Picked.Kits.Proof.tied takes m kit room)⟩
end KL.Arch
