-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchTop.lean: batches, for one setup and for rooms, in the definition of KL/ArchBatch. One proof serves the requests of several clients; each checks its own, with its bits. The errors are those of the single theorem. Built, not claimed.
Limits. Those at the heads of KL/ArchBatch, KL/ArchRequestTop and KL/ArchTop. The places of a batch follow room, requests and a fresh draw, not the secrets or earlier batches. Here the simulator is told the law's whole table, which hides others' requests only as far as the law ignores them; the tops that declare the sizes alone are in KL/ArchBatchSizes.
A request lies at the place of its number in the list; no slot is drawn, and fillers are up to who forms the batch. Each part goes to its client alone; for clients with wrong or refused requests see KL/ArchBatchWrongTop. Not stated for batches: other seals than the indexer's, and a check of all places at once. Honest proofs lie in total rooms. The commitment to a request doesn't fix its score. No program is tied to this prover.
Definitions: KL/ArchBatch (notion), ArchBatchSystem (steps), ArchBatchMoved, ArchBatchScheme. -/
import KL.ArchBatchScheme
import KL.ArchBatchOne
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open CommitAndProve.Architecture.FromKeyed (byKeyInBatches_isSecure)
open KL.Keyed.InBatches (Asked proofFor)
open Lifetime (turns)
namespace Proof
section
open Keyed Keyed.InBatches
variable {M Mode Tag W S Key Room : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {Y : Paths.Outer (Indexed.paired modes place)} {part Fits provider} {index : DeterministicOracleAlgorithm (Mode → Paths.Indexed Tag)} {model safeguard inner count}
theorem faithful {room : Mode → Room} {home : Room → Mode} (alike : ∀ h name, index.evaluate h (home (room name)) = index.evaluate h name) :
    (RoomKeys.unnamed (A := (batched Y part Fits provider id index model safeguard inner count).byKey.argument) (room := room) (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) home id (.refl _) (.refl _)).Faithful :=
  Arch.Proof.faithful_of fun f => ⟨_, CommitKeys.index_run (InBatches.Proof.index_runs f), fun name => congrArg (fun made : Paths.Indexed Tag => ((name, made), name, made.tag, made.sealed)) (alike ..)⟩
theorem parts {Told Group Asked'} [Inhabited Told] {X : BatchedByKey 256 Key W S Asked Told Group} {Q : Seats Key Asked Room Asked'} {P} (k : X.batching.HasParts) : (X.moved Q P).batching.HasParts :=
  ⟨fun π => let ⟨shared, own, e⟩ := k.1 π.2; ⟨(π.1, shared), own, congrArg (π.1, ·) e⟩, k.2.map fun spare shared => spare shared.2⟩
theorem hasParts {key : Key → Mode} {index} : (batched Y part Fits provider key index model safeguard inner count).byKey.batching.HasParts :=
  ⟨fun π => ⟨⟨π.names, π.safeguardNames, π.batch⟩, (π.client, π.evidence), rfl⟩, ⟨fun _ => ([], [])⟩⟩
end
/-- The same keys, openings, extractor and steps 5 and 7, also on links. -/
def Same {Key W S Told} (own : BatchedByKey 256 Key W S Request Told Unit) (other : Named 256 Key W S Request Unit) : Prop := let A := own.argument; let B := other.argument
  (A.Keys = B.Keys ∧ A.Commitment = B.Commitment ∧ A.CommitProof = B.CommitProof ∧ A.Proof = B.Proof ∧ own.linking.Link = other.linking.Link ∧ own.linking.LinkProof = other.linking.LinkProof) ∧
  (A.index ≍ B.index ∧ A.opensModel ≍ B.opensModel ∧ A.opensSafeguards ≍ B.opensSafeguards ∧ own.extractor.model ≍ other.extractor.model ∧ own.extractor.safeguards ≍ other.extractor.safeguards) ∧
  A.verifyModel ≍ B.verifyModel ∧ A.verifySafeguards ≍ B.verifySafeguards ∧ A.verify ≍ B.verify ∧ (own.linking.verifyLink · ()) ≍ other.linking.verifyLink ∧ own.linking.verifyOn ≍ other.linking.verifyOn
open Keyed Keyed.InBatches in
theorem sameAhead {M Mode W S Room X : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {Y : Paths.Outer (Indexed.paired modes place)} {part Fits P P' model safeguard inner count} (base : DeterministicOracleAlgorithm X) (at' : X → Mode → Paths.Indexed Tag)
    {room : Mode → Room} {home allows Takes} {placing : Placing room} {other : Arch.Placing room Takes} : let key (name : Mode × Fin 42) : Mode × ℕ := (name.1, name.2); let index := base.bind fun x => .done fun name : Mode × Fin 42 => at' x name.1
    ∀ sim, Same ((batched Y part Fits P id (base.bind fun x => .done (at' x)) model safeguard inner count).byKey.moved (placing.seats allows) (.unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) home id (.refl _) (.refl _)))
      (((Once.ahead Y part Fits P' key index).named (Indexed.extractor Y.inner part Fits _ key index model safeguard) sim).moved (other.moves allows) (.unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (home ·, 0) key (.refl _) (.refl _))) := fun _ =>
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨heq_of_eq (by
    simp only [BatchedByKey.moved, Named.moved, Moves.argument, Batched.byKey, batched, CommitKeys.batched, CommitKeys.named, CommitKeys.argument, indexedBy, Indexed.argumentBy, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl),
    .rfl, .rfl, .rfl, .rfl⟩, .rfl, .rfl, .rfl, .rfl, .rfl⟩
variable [Lifetime]
theorem some : 0 < turns := by have := Lifetime.least; omega
theorem forSetup {providers : OneSetup.Providers} {placings ζ} (planner : Keyed.OneSetup.Planner) (k : ∀ pp (passes : Keyed.Once.OneSetup.Passes pp), (Keyed.InBatches.OneSetup.keyed passes.toPasses (providers pp passes.toPasses)).named.Secure (Keyed.InBatches.OneSetup.forBatches pp)
      pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) ζ) :
    (OneSetup.scheme providers placings planner).IsSecure (fun spec par => Keyed.Once.OneSetup.Passes ⟨planner spec par, spec, par⟩) 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) ζ := by
  have each pp (passes : Keyed.Once.OneSetup.Passes pp) := moved (R := Keyed.InBatches.relation id (fun _ => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) pp.files.Admitted) (R' := Arch.OneSetup.relation Arch.OneSetup.alone pp) (placing := placings pp passes.toPasses) (allows := fun _ => pp.files.allows) (P := OneSetup.roomKeys passes.toPasses (providers pp passes.toPasses)) (group := fun _ => ())
    (faithful fun _ _ => by rw [Keyed.InBatches.OneSetup.index, through_evaluate_bind]; rfl) (fun _ _ _ _ => Arch.Proof.holds_iff) (Batched.byKey_secure (k pp passes)) (Keyed.InBatches.blind (model := pp.files.extractor) (safeguard := pp.files.safeguardExtractor))
    (Keyed.InBatches.OneSetup.places passes.toPasses.setup passes.formed ((Keyed.InBatches.OneSetup.short passes).mono (fun _ => id) (by norm_num)))
  refine byKeyInBatches_isSecure (fun _ _ => BatchedByKey.ifPasses_secure fun passes => ?_) (fun _ _ => BatchedByKey.ifPasses_onLinks fun passes => (each _ passes).2)
    fun _ _ passes => ⟨BatchedByKey.ifPasses_givesKeys (fun _ => (Moves.givesKeys _).2 (Keyed.CommitKeys.givesKeys fun f => ⟨_, Keyed.InBatches.Proof.index_runs f⟩)) passes, ⟨⟨()⟩, fun _ => ⟨(), rfl⟩⟩, some, fun _ => passes.requests.1⟩
  simp only [OneSetup.onBatches, dif_pos passes.toPasses, exists_prop_of_true passes.toPasses]; exact (each _ passes).1
theorem forRooms {providers : Rooms.Providers} {placings ζ} (planner : Keyed.Rooms.Planner) (k : ∀ pp (passes : Keyed.Once.Rooms.Passes pp), (Keyed.InBatches.Rooms.keyed passes.toPasses (providers pp passes.toPasses)).named.Secure (Keyed.InBatches.Rooms.forBatches pp)
      pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) ζ) :
    (Rooms.scheme providers placings planner).IsSecure (fun spec par => Keyed.Once.Rooms.Passes (planner.derive spec par)) 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) ζ := by
  have each pp (passes : Keyed.Once.Rooms.Passes pp) := moved (R := Keyed.InBatches.relation id pp.Valid pp.IsVerdict pp.Admitted) (R' := Arch.Rooms.relation Arch.Rooms.alone pp) (placing := placings pp passes.toPasses) (allows := fun ρ => (pp.room ρ).allows) (P := Rooms.roomKeys passes.toPasses (providers pp passes.toPasses)) (group := fun _ => ())
    (faithful fun _ _ => Arch.Proof.inRooms passes.rooms _ _ (by rfl)) (fun _ _ _ _ => Arch.Proof.holds_iff) (Batched.byKey_secure (k pp passes)) (Keyed.InBatches.blind (model := passes.rooms.extractor) (safeguard := passes.rooms.safeguardExtractor))
    (Keyed.InBatches.Rooms.places passes.formed (Keyed.Once.Rooms.Proof.fewIndex passes.formed _))
  refine byKeyInBatches_isSecure (fun _ _ => BatchedByKey.ifPasses_secure fun passes => ?_) (fun _ _ => BatchedByKey.ifPasses_onLinks fun passes => (each _ passes).2)
    fun _ _ passes => ⟨BatchedByKey.ifPasses_givesKeys (fun _ => (Moves.givesKeys _).2 (Keyed.CommitKeys.givesKeys fun f => ⟨_, Keyed.InBatches.Proof.index_runs f⟩)) passes, ⟨⟨(0 : Fin _)⟩, fun _ => ⟨(0 : Fin _), rfl⟩⟩, some, fun _ => passes.requests.1⟩
  simp only [Rooms.onBatches, dif_pos passes.toPasses, exists_prop_of_true passes.toPasses]; exact (each _ passes).1
end Proof
variable [Lifetime]
open Keyed.InBatches in
/-- **Batches for one setup**, for every planner, all rules and every law of the places, with the law's table declared as shown. -/
theorem isSecure (planner : Keyed.OneSetup.Planner) (rules : Keyed.OneSetup.Rules) (placings) :
    (OneSetup.scheme (OneSetup.byRule rules) placings planner).IsSecure (fun spec par => Keyed.Once.OneSetup.Passes ⟨planner spec par, spec, par⟩) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Proof.forSetup planner fun pp passes => let rule := rules pp passes.toPasses
    OneSetup.secure passes (Keyed.Once.OneSetup.Proof.opens rule) (OneSetup.Proof.complete passes.formed OneSetup.Proof.asks rule) (OneSetup.Proof.hidden passes.formed OneSetup.Proof.asks rule) Keyed.InBatches.Proof.back
open Keyed.InBatches in
/-- **With drawn tables and all draws from keys.** Keys add turns^2 / 2^195. -/
theorem isSecure_fromKeys (planner : Keyed.OneSetup.Planner) (runs placings) :
    (OneSetup.scheme (OneSetup.fromKeys runs) placings planner).IsSecure (fun spec par => Keyed.Once.OneSetup.Passes ⟨planner spec par, spec, par⟩) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  Proof.forSetup planner fun pp passes => let run := runs pp passes.toPasses
    OneSetup.secure passes (OneSetup.Proof.openedFromKeys run.rules run.keys) (OneSetup.Proof.completeFromKeys passes.formed OneSetup.Proof.asks run.rules run.keys) (OneSetup.Proof.hiddenFromKeys passes.formed OneSetup.Proof.asks run.rules run.keys) Keyed.AsRun.Proof.back
open Keyed.InBatches in
/-- **Batches for rooms.** -/
theorem isSecure_forRooms (planner : Keyed.Rooms.Planner) (rule : Keyed.Rooms.Rule) (placings) :
    (Rooms.scheme (Rooms.byRule rule) placings planner).IsSecure (fun spec par => Keyed.Once.Rooms.Passes (planner.derive spec par)) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Proof.forRooms planner fun pp passes => let own := rule pp passes.toPasses
    Rooms.secure passes (Keyed.AsRun.Rooms.Proof.opens · own) (Rooms.Proof.complete passes (Rooms.Proof.asks _)) (Rooms.Proof.hidden passes (Rooms.Proof.asks _)) Keyed.InBatches.Proof.back
open Keyed.InBatches in
theorem isSecure_forRooms_fromKeys (planner : Keyed.Rooms.Planner) (runs placings) :
    (Rooms.scheme (Rooms.fromKeys runs) placings planner).IsSecure (fun spec par => Keyed.Once.Rooms.Passes (planner.derive spec par)) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  Proof.forRooms planner fun pp passes => let run := runs pp passes.toPasses
    Rooms.secure passes (Rooms.Proof.openedFromKeys run.rules run.keys) (Rooms.Proof.completeFromKeys passes (Rooms.Proof.asks _) run.keys) (Rooms.Proof.hiddenFromKeys passes (Rooms.Proof.asks _) run.keys) Keyed.AsRun.Proof.back

/-! ## One client -/

/-- **One client.** With each request in a batch of one these schemes are secure in KL/ArchNotion at the same errors, with the places declared as shown. They share keys and checks with those of KL/ArchRequestTop (sameVerifier), not prover or simulator. -/
theorem oneClient {α β ε ζ} :
    (∀ providers placings planner Admits, let X := OneSetup.scheme providers placings planner; X.IsSecure Admits α β ε ζ → ∃ spare, (X.alone spare).IsSecure Admits α β ε ζ) ∧
    ∀ providers placings planner Admits, let X := Rooms.scheme providers placings planner; X.IsSecure Admits α β ε ζ → ∃ spare, (X.alone spare).IsSecure Admits α β ε ζ :=
  ⟨fun providers placings _ _ secure => have k pp : (OneSetup.named providers placings pp).batching.HasParts := BatchedByKey.ifPasses_hasParts fun _ => Proof.parts Proof.hasParts
      ⟨fun pp => (k pp).2.some, secure.alone _ fun pp => (k pp).1⟩,
    fun providers placings _ _ secure => have k pp : (Rooms.named providers placings pp).batching.HasParts := BatchedByKey.ifPasses_hasParts fun _ => Proof.parts Proof.hasParts
      ⟨fun pp => (k pp).2.some, secure.alone _ fun pp => (k pp).1⟩⟩
/-- **Keys and a client's check are those of KL/ArchRequestTop.** The tie to klv pair: KL/ArchBatchProgram. -/
theorem sameVerifier :
    (∀ (pp : Keyed.OneSetup.PublicParameters) (passes : pp.Passes) provider placing (rule : Keyed.OneSetup.Rule passes) other, Proof.Same (OneSetup.keyed passes provider placing) (Arch.OneSetup.keyed rule other)) ∧
    ∀ (pp : Keyed.Rooms.PublicParameters) (passes : pp.Passes) provider placing (rule : passes.Rule) other, Proof.Same (Rooms.keyed passes provider placing) (Arch.Rooms.keyed rule other) :=
  ⟨fun pp passes _ _ _ _ => Proof.sameAhead (modes := pp.files.tagged) (place := id) (pp.files.sealing.make passes.first) (fun made _ => made) _,
    fun _ passes _ _ _ _ => Proof.sameAhead (modes := Keyed.Indexed.Rooms.modes passes.rooms) (place := Keyed.Indexed.Rooms.place _) _ (fun (made : List _) mode => made.getD mode.1 _) _⟩
/-- **With whole slots and a rule for the places, the declared value is the same for all batches.** A client's place p still shows that more than p requests stand in the list, unless who forms it adds fillers. For a setup and rooms; all forms are in KL/ArchBatchSizes. -/
theorem nothingShows : (∀ (placings : OneSetup.Placings) pp, (∀ passes, (placings pp passes).draws = 0) → ¬pp.files.shared → ∀ data data' l l', let shown := (OneSetup.onBatches placings).shown pp (); shown data l = shown data' l') ∧
    ∀ (placings : Rooms.Placings) pp ρ, (∀ passes, (placings pp passes).draws = 0) → ¬(pp.room ρ).shared → ∀ data data' l l', let shown := (Rooms.onBatches placings).shown pp ρ; shown data l = shown data' l' := by
  have one (files : PublicFiles) (whole : ¬files.shared) : Subsingleton files.Places := by obtain ⟨_, _, _ | _⟩ := files; exacts [inferInstanceAs (Subsingleton Unit), absurd rfl whole]
  refine ⟨fun placings pp rule whole _ _ l l' => ?_, fun placings pp ρ rule whole _ _ l l' => ?_⟩
  · simp only [OneSetup.onBatches]; split; swap; · rfl
    rw [rule]; exact congrArg (fun x => [(x, ())]) ((one _ whole).elim ..)
  · simp only [Rooms.onBatches]; split; swap; · rfl
    rename_i passes; rw [rule]; refine congrArg (fun x => [(x, ())]) ?_
    have a := (placings pp passes).stays ρ l 0; have b := (placings pp passes).stays ρ l' 0
    revert a b; generalize (placings pp passes).place ρ l 0 = x, (placings pp passes).place ρ l' 0 = y
    obtain ⟨_, x⟩ := x; obtain ⟨_, y⟩ := y; rintro rfl ⟨⟩; exact congrArg _ ((one _ whole).elim ..)

/-! ## Not empty -/

/-- **There are rules for the places**, without a draw, under which a room takes each batch that some of its places admit: so each request that KL/ArchRequestTop takes alone, and with whole slots any such requests, up to the number of slots.
With Arch.Top.notEmpty, right and wrong requests exist behind the programs' yeses. Shared slots, and providers: KL/ArchBatchMet. -/
theorem notEmpty :
    (∃ placings : OneSetup.Placings, (∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ (pp : Keyed.OneSetup.PublicParameters) (_ : pp.Passes), let takes := (OneSetup.onBatches placings).room pp (); let one := (Arch.OneSetup.relation Arch.OneSetup.alone pp).takes ()
      (∀ places l, pp.files.Admitted places (l.map fun x => Keyed.alone x.score x.below) → takes l) ∧ (∀ x, one x → takes [x]) ∧ (¬pp.files.shared → ∀ l, l.length ≤ pp.files.schedules.slots → (∀ x ∈ l, one x) → takes l)) ∧
    ∃ placings : Rooms.Placings, (∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ (pp : Keyed.Rooms.PublicParameters) (_ : pp.Passes) ρ, let takes := (Rooms.onBatches placings).room pp ρ; let one := (Arch.Rooms.relation Arch.Rooms.alone pp).takes ρ
      (∀ places l, pp.Admitted ⟨ρ, places⟩ (l.map fun x => Keyed.alone x.score x.below) → takes l) ∧ (∀ x, one x → takes [x]) ∧ (¬pp.first ρ → ¬(pp.room ρ).shared → ∀ l, l.length ≤ (pp.room ρ).schedules.slots → (∀ x ∈ l, one x) → takes l) := by
  have whole {files : PublicFiles} (no : ¬files.shared) (places) {l : List Request} (few : l.length ≤ files.schedules.slots) (each : ∀ x ∈ l, ∃ other, files.Admitted other [Keyed.alone x.score x.below]) : files.Admitted places (l.map fun x => Keyed.alone x.score x.below) := by
    obtain ⟨_, _, _ | _⟩ := files; swap; · exact absurd rfl no
    exact ⟨(List.length_map _).trans_le few, List.forall_mem_map.2 fun x m => let ⟨_, k⟩ := each x m; k.2 _ (.head _)⟩
  constructor
  · choose placings rule k using fun (pp : Keyed.OneSetup.PublicParameters) (passes : pp.Passes) => placed (room := fun _ : pp.files.Places => ()) (fun _ => ⟨passes.first, rfl⟩) pp.files.Admitted
    exact ⟨placings, rule, fun pp passes => ⟨fun places l y => ⟨passes, k pp passes places l y⟩, fun x ⟨_, places, _, y⟩ => ⟨passes, k pp passes places [x] y⟩,
      fun no l few each => ⟨passes, k pp passes passes.first l (whole no _ few fun x m => let ⟨_, places, _, y⟩ := each x m; ⟨places, y⟩)⟩⟩⟩
  · choose placings rule k using fun (pp : Keyed.Rooms.PublicParameters) (passes : pp.Passes) => placed (room := fun mode : pp.Mode => mode.1) (fun ρ => ⟨Arch.Rooms.home passes ρ, rfl⟩) pp.Admitted
    refine ⟨placings, rule, fun pp passes ρ => ⟨fun places l y => ⟨passes, k pp passes ⟨ρ, places⟩ l y⟩, ?_, fun total no l few each => ⟨passes, k pp passes (Arch.Rooms.home passes ρ) l ⟨total, whole no _ few fun x m => ?_⟩⟩⟩⟩
    · rintro x ⟨-, mode, rfl, y⟩; exact ⟨passes, k pp passes mode [x] y⟩
    · obtain ⟨-, ⟨_, places⟩, rfl, y⟩ := each x m; exact ⟨places, y.2⟩
end KL.Arch.InBatches
