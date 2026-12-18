-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsCompiled.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 with bits, from the general compiler and with tables. After KL/FinalOnceCompiled and FinalOnceKits. -/
import KL.FinalBits
import KL.FinalOnceCompiled
import KL.SixBits
noncomputable section
open scoped ENNReal Classical
namespace KL.Paths.Outer
open FlashProve FlashProve.Compiler VerifiableInference
variable {Mode W S : Type} {modes : Modes (Mode × Tag) W S ℕ} (Y : Outer modes) (allows : Mode → List Token → Bool) (slots : Mode → ℕ) (right : Mode → List Token → List Token → ℕ → Prop)
  (hash : Hash) (commitment : Commitment) (published : List ProofFiles) (batch : Mode × (sealedProofs Mode Tag ℕ).BatchFile)
/-- As Takes and TakesSlot, below classes and the end rule. -/
def TakesBare (member : ClientRequest) (client : Bytes) (given : SlotOpening) : Prop := ∃ first ∈ published.head?, ∃ bits ∈ given.2, right batch.1 member.prompt member.output bits ∧ (allows batch.1 member.prompt →
  Check.at hash (Y.verifyRequest allows (commitment, first.safeguardCommitment) ⟨member.prompt, member.output, bits⟩ (Y.inner.proofOf first batch.1 batch.2.1 { batch.2.2.1 with client }) given.1) = some ())
def TakesSlotBare (slot : ℕ) (opening : Option Bytes) : Prop := slot < slots batch.1 → ∃ first ∈ published.head?, ∃ given ∈ opening, ∃ bits,
  Check.at hash (Y.verifyCommitted (commitment, first.safeguardCommitment) slot bits (Y.inner.proofOf first batch.1 batch.2.1 batch.2.2.1) given) = some ()
variable {Y slots right hash}
theorem AllPass.openable {relation first} {view : ServiceView (sealedProofs Mode Tag ℕ)} (k : Y.AllPass relation right slots hash first view) (head : first ∈ view.published.head?)
    (one : ∀ m p o, relation m p o → ∀ a b, right m p o a → right m p o b → a = b) :
    Openable fileOf (fun m f => some (m, f)) (Y.TakesBare allows right hash view.commitment view.published) (Y.TakesSlotBare slots hash view.commitment view.published) view := by
  rintro turn mode file l e _ ⟨⟩ all p
  obtain ⟨bitCheck, ⟨shared, empty, guard, verdicts, read, each⟩, got⟩ := k turn _ e
  cases got _ p
  have some' := some_of_all read
  simp only [readSome, Check.at_bind, Option.bind_eq_some_iff] at some'
  obtain ⟨b, batch, -, -, all⟩ := some'
  have opens slot (lt : slot < slots mode) := mapM_at slot all (y := (slot, verdicts slot)) (by rw [List.getElem?_map, List.getElem?_range lt]; rfl)
  refine ⟨?_, fun slot lt => let ⟨o, u, v⟩ := opens slot lt; ⟨first, head, o, u, verdicts slot, by simp only [verifyCommitted, Check.at_bind, batch, Option.bind_some]; erw [v]; simp⟩⟩
  rintro member ⟨slot, _ | client⟩ a _ ⟨⟩
  have g := each member slot _ a
  split at g; swap; · cases g
  obtain ⟨o, u, -⟩ := opens slot g.1.1; obtain ⟨bits, named, is⟩ := g.1.2 rfl
  refine ⟨(o, bitCheck.2.2[slot]?), congrArg (Option.map _) u, first, head, bits, named, is, fun listed => ?_⟩
  have := passesHanded (blank := file.1.1) (allows := allows) (request := member) (own := (slot, some client)) (bitCheck := bitCheck) (bits := bits) head
    ⟨shared, empty, guard, verdicts, read, fun _ _ _ m => by cases List.mem_singleton.1 m; exact (if_pos ‹_›).mpr g⟩ ‹_› (fun _ y => one _ _ _ ‹_› _ _ y is) listed
  simpa only [Sealing.handed, bothOf, List.headD_eq_head?_getD, show view.published.head? = some first from head, Option.getD_some, Option.elim, seatOf, openingAt, Option.map_some, Option.bind_some, show bitCheck.2.1[slot]? = some o from u] using this
end KL.Paths.Outer
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof
section
variable {setup : Setup} (formed : setup.FormedOnce)
/-- The compiled verifier of requests takes what is handed out. -/
abbrev TakenAsCompiled {M F K} (file : K → Option (ℕ × Bytes)) (pick : M → F → Option (setup.Places × (keyedBatches Unit).BatchFile)) (safeguard : setup.Safeguard) (weights : setup.Weights) (hash : Hash) (view : ServiceView ((proving M (List ProofFiles) F K).withBits SlotOpening)) : Prop :=
  SearchesFind hash → Accepted file pick (setup.compiledOnce.TakesBare (fun _ => setup.allows) (setup.kernel.IsRight · weights.1 safeguard.1) hash view.commitment view.published)
    (setup.compiledOnce.TakesSlotBare (fun _ => setup.schedules.slots) hash view.commitment view.published) view
omit formed in
theorem Once.Proof.oneRight (w : setup.Weights) (s : setup.Safeguard) (m p o) (y : setup.kernel.relation w m p o) (a b) (u : setup.kernel.IsRight m w.1 s.1 p o a) (v : setup.kernel.IsRight m w.1 s.1 p o b) : a = b :=
  (Final.Proof.oneVerdict setup w s ((Final.Proof.relation_iff ..).1 y).1).unique ((Final.Proof.right_iff ..).1 u) ((Final.Proof.right_iff ..).1 v)
include formed
attribute [local irreducible] ZeroKnowledgeBy in
/-- **4 and 5 with bits below classes and the end rule, from the general theorems**, with links, where searches for work find. -/
theorem once_servesAsCompiledWithBits [Lifetime] (provider standIn : Provider setup) (same : standIn.plans = provider.plans) {safeguard weights} (routine : Routine setup provider.plans safeguard weights) {budget} (renews : provider.Renews budget) (queries asks : ℕ) :
    let service := Service.handsBitsInTurns ((provider.bareRenewingBehind setup.stamping budget routine).recast (Setup.addingBehindLinked setup.stamping fun _ => id)); let limits := Limits.withLinks ⟨provider.tables.admits, Lifetime.turns, queries, asks⟩
    HoldsInEveryRun service limits (TakenAsCompiled fileInTurn batchIn safeguard weights) ∧
    ∃ more ≤ queries + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 49, ZeroKnowledgeBy (standIn.opensBelowWithLinks formed.1 setup.stamping (fun _ => id) budget).simulator service
      (bitsLeak servedSlots bitsInTurn (leakWithLinks (setup.kernel.tells provider.tables (weights, safeguard)))) limits
      (linkBound budget.links Lifetime.turns more (tier setup.schedules.pair) + openingPrice queries Lifetime.turns (2 ^ 24)) := by
  obtain ⟨a, more, le, b⟩ := once_servesAsCompiled formed provider standIn same routine renews queries Lifetime.turns
  refine ⟨?_, more, le, (standIn.opensBelowWithLinks formed.1 setup.stamping (fun _ => id) budget).hides ?_ le_rfl b asks⟩
  · intro run h view seen finds
    obtain ⟨below, k, shows⟩ := holds le_rfl a asks run h view seen; obtain ⟨first, m, -, within, -, k⟩ := k finds
    rw [(Prod.mk.inj shows.1).1, (Prod.mk.inj shows.1).2]; exact (Openable.withLinks within (k.openable _ m (Once.Proof.oneRight weights safeguard))).accepted Openable.seatsInTurn shows
  rintro ⟨_ | m, l⟩ told u
  · cases (PMF.mem_support_pure_iff ..).1 u; nofun
  obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; rintro _ ⟨⟩; cases (PMF.mem_support_pure_iff ..).1 v; exact numbers ⟨m, l⟩
attribute [local irreducible] ZeroKnowledgeBy in
/-- **The same on one copy**, from the library's completeness and hiding of the oracle proof that holds the words, for the provider's own tables. -/
theorem once_servesFromTheOracleProofWithBits (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights) (batches queries asks : ℕ) :
    let provers made := provider.taggedUnder (setup.stamped setup.own made) provider.tables setup.kernel.forest
    let service := Service.handsBits ((Service.after setup.stamping.run fun made => (provers made).service (weights, safeguard)).recast (Setup.addingBehind setup.stamping fun _ => id)); let limits : Limits setup.Places := ⟨provider.tables.admits, batches, queries, asks⟩
    HoldsInEveryRun service limits (TakenAsCompiled fileOf (fun places file => some (places, file)) safeguard weights) ∧
    ∃ more ≤ queries + batches * (5 * 2 ^ 47 + 4) + 2 ^ 49, ZeroKnowledgeBy (provider.opensBelow formed.1 setup.stamping fun _ => id).simulator service
      (bitsLeak (servedSlots <| some ·) bitsAt (setup.kernel.tells provider.tables (weights, safeguard))) limits
      (setup.kernel.leakError provider.planned (up provider.plans.tails.count) batches more + openingPrice queries batches (2 ^ 24)) := by
  obtain ⟨a, more, le, b⟩ := once_servesFromTheOracleProof formed provider safeguard weights batches queries batches
  refine ⟨?_, more, le, (provider.opensBelow formed.1 setup.stamping fun _ => id).hides (fun x _ u => by cases (PMF.mem_support_pure_iff ..).1 u; exact numbers x) le_rfl b asks⟩
  intro run h view seen finds
  obtain ⟨below, k, shows⟩ := holds le_rfl a asks run h view seen; obtain ⟨first, m, -, -, k⟩ := k finds
  rw [(Prod.mk.inj shows.1).1, (Prod.mk.inj shows.1).2]; exact (k.openable _ m (Once.Proof.oneRight weights safeguard)).accepted Openable.seatsAlone shows
end
namespace Beside
variable [Lifetime] {J : Beside} (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets}
include room
/-- **4 and 5 with bits for kits, with tables**, for files as they are and for sealed ones. -/
theorem serveWithBits : let K := J.runBy others; let price {I : Interface} (keys : Option (KeyPlan I.Call)) : ℝ≥0∞ := if keys.isSome then Lifetime.square / 2 ^ 195 else 0
    (let Serves service error := ServesWithBits (I := J.keyedInterface) () openingAt seatInTurn service J.limits (OnceServed (J := K) x) (Accepted (J := K) x) (bitsSimulator standIn.secrets formed standIn.tables) (bitsLeak (J := K) x) (error + Lifetime.turns / 2 ^ 166)
      let unruled (tables : K.Tables) := onceKeying (J := K) x (taggedBesideUnder tables · x)
      (∀ tables : K.Tables, Tied tables x → Serves ((unruled tables).underRule endRule) J.onceError) ∧ ∀ count (tables : Fin (count + 1) → K.Tables), (∀ c, Tied (tables c) x) → ∀ keys,
        Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (tables c)) (J.onceError + price keys)) ∧
    ∀ sealer : RandomizedOracleAlgorithm J.Seal, sealer.QueryBound (2 ^ 32) →
      let Serves service error := ServesWithBits (I := J.keyedInterface.also J.Seal) () openingAt seatInTurn service J.limits (UnderTheSeal (sealer.underRule endRule) (OnceServedUnder (J := K) x)) (AcceptedSealed (J := K) x)
        (sealedBitsSimulator standIn.secrets formed standIn.tables sealer) (bitsLeak (J := K) x) (error + Lifetime.turns / 2 ^ 166)
      let unruled (tables : K.Tables) := sealedOnceKeying (J := K) x sealer (taggedBesideUnder tables · x)
      (∀ tables : K.Tables, Tied tables x → Serves ((unruled tables).underRule endRule) J.onceError) ∧ ∀ count (tables : Fin (count + 1) → K.Tables), (∀ c, Tied (tables c) x) → ∀ keys,
        Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (tables c)) (J.onceError + price keys) :=
  have k := onceServe (others := others) (x := x) formed room standIn; have fine := fineKits (J := J.runBy others) x
  ⟨⟨fun t y => serves _ fine (takenKits (J := J.runBy others)) (k.1.1 t y) turns, fun n t y keys => serves _ fine (takenKits (J := J.runBy others)) (k.1.2 n t y keys) turns⟩,
    fun s few => ⟨fun t y => serves _ fine (takenSealedKits (J := J.runBy others)) ((k.2 s few).1 t y) turns, fun n t y keys => serves _ fine (takenSealedKits (J := J.runBy others)) ((k.2 s few).2 n t y keys) turns⟩⟩
end Beside
end KL.Final
