-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchPickedMore.lean: KL/ArchPickedAll for any keys, for kits that share a commitment, and under a pinned root. The errors and limits are those of KL/PickedKeys, PickedSharedTop and PickedRootedTop; those of KL/ArchRequestTop hold too. -/
import KL.ArchPickedAll
import KL.PickedKeys
import KL.PickedRootedTop
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {Key M G Rq Sh Room Asked Group : Type}
variable [Nonempty Asked] {N : ByKeyAfter 256 Key M G Rq Sh Group} {X : Moves Key Rq Room Asked} {P : RoomKeys N.argument X.room} {R : Relation Key M G Rq Sh} {R' : Relation Room M G Asked Sh} {group : Room → Group} (faithful : P.Faithful) (C : X.Carries R R')
include faithful C
theorem ByKeyAfter.Hides.moved {requests links turns n most ε c} (k : N.Hides R (group <| X.room ·) requests links turns n most ε c) : (N.moved X P).Hides R' group requests links turns n most ε c :=
  let ⟨any⟩ := ‹Nonempty Asked›; have b := Moves.linkedCarries (L := N.linking) (group := group) any faithful C (Moves.tagged_byGroup (links := links) (N := requests) (turns := turns))
  ⟨k.1.map _, Overlay.Through.completeness b k.2.1, fun l le => Overlay.Through.hidesAt b (Moves.linkedSimulates any faithful C _) (k.2.2 l le)⟩
end CommitAndProve.Preprocessing
namespace KL.Arch.Picked
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Given CommitAndProve CommitAndProve.Preprocessing
open KL.Picked (sound soundByKey broughtGame openGame pickedError Falls FallsByKey)
open CommitAndProve.Architecture.FromKeyed (hashed hashed_isSecure hashedByKey hashedByKey_isSecure)
open KL.Arch.Proof
open Lifetime (turns)
variable [Lifetime]

/-! ## Any keys -/

namespace Any
open Keyed.Any (Planner PublicParameters Par)
open KL.Picked.Any (Sealer Digests digests below Admitted)
variable (most : ℕ) {pp : PublicParameters} {passes : pp.Passes}
def roomKeys (bytes) (rule : passes.Rule) : RoomKeys (KL.Picked.Any.keyed passes bytes below rule).argument (·.1.1) := ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => pp.key name, fun name _ => pp.key name⟩
def named (rule : Keyed.Any.Rule) (placings : Arch.Any.Placings Arch.Any.alone) (pp : PublicParameters) (d : Digests pp) : NamedAfter 256 pp.Name pp.Weights pp.Safeguard Request Unit :=
  .ifPasses (KL.Picked.Any.Takes most pp d) fun takes => let bytes := d.1 takes.toAreKeys; let own := rule pp takes.toPasses
    (KL.Picked.Any.keyed takes.toPasses bytes below own).moved ((placings pp takes.toPasses).moves fun ρ => (pp.publicFiles ρ).allows) (roomKeys bytes own)
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (rule : Keyed.Any.Rule) (placings : Arch.Any.Placings Arch.Any.alone) : HashedScheme 256 (Arch.Any.claims Arch.Any.alone) :=
  NamedAfter.scheme (C := Arch.Any.claims _) planner.derive (fun pp => (digests most sealer pp).asExperimentStep.toCommitAndProve) (named most rule placings) Par.requests Par.links fun _ => turns
variable {most}
/-- **Any keys** whose numbers lie below a bound: a key is the number of its setup. -/
theorem isPreprocessingArgument (planner : Planner) {asks} (few : asks + 138 * most ≤ 2 ^ 40) (sealer : Sealer asks) (rule : Keyed.Any.Rule) (placings) : let ε a b := pickedError (asks + 138 * most + 4) (a + b)
    (scheme most planner sealer rule placings).IsSecure (fun pp d => (named most rule placings pp d).simulator) (fun spec par => Admitted most sealer (planner.derive spec par)) (fun pp d => (named most rule placings pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  have C pp (passes : PublicParameters.Passes pp) := carriesAlike (allows := fun ρ => (pp.publicFiles ρ).allows) (R := pp.relation) (R' := Arch.Any.relation Arch.Any.alone pp) (placings pp passes) (fun _ _ _ _ => holds_iff) fun _ _ => And.right
  have faithful {pp} {passes : PublicParameters.Passes pp} bytes (rule : passes.Rule) : (roomKeys bytes rule).Faithful := late
  obtain ⟨a, b, c⟩ := sound (made := fun i : _ × _ => named most rule placings (planner.derive i.1 i.2)) (R := fun i => Arch.Any.relation Arch.Any.alone (planner.derive i.1 i.2)) (ε := pickedError (asks + 138 * most + 4))
    (broughtGame 0) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (fun i => .step (.of (KL.Picked.Any.Proof.tested sealer _).queryBound))
    (fun _ _ => .ifPasses fun takes => (KL.Picked.Any.Proof.falls below takes _ fun _ => KL.Picked.Any.Proof.tied takes).moved (faithful _ _) (C _ _)) (fun _ => (KL.Picked.Proof.within (by omega) (by omega)).1) fun _ => (KL.Picked.Proof.within (a := 0) (Nat.zero_le _) (by omega)).2
  exact ⟨fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f
      ⟨(congrArg (fun X : NamedAfter .. => PrCoins f X.argument.index {none} = 0) (NamedAfter.ifPasses_pos takes)).mpr ((Moves.givesKeys _).2 (KL.Picked.keysLate _) f), ⟨Keyed.Any.PublicParameters.base _⟩, takes.requests.1⟩⟩, ⟨a, b, c⟩,
    NamedAfter.servesAndHides (C := Arch.Any.claims _) (KL.Picked.Any.Proof.few few sealer) Keyed.Once.plainError_le fun _ _ _ => .ifPasses fun takes => (KL.Picked.Any.Proof.hides takes.toChecked _ _).moved (faithful _ _) (C _ _)⟩
theorem isArgument (planner : Planner) {asks} (few : asks + 138 * most ≤ 2 ^ 40) (sealer : Sealer asks) (rule : Keyed.Any.Rule) (placings) : let ε a b := pickedError (asks + 138 * most + 4) (a + b)
    (hashed (scheme most planner sealer rule placings) (·.par.requests) (·.par.links) (fun _ => turns) (fun pp d => (named most rule placings pp d).extractor) fun pp d => (named most rule placings pp d).simulator).IsSecure
      (fun spec par => Admitted most sealer (planner.derive spec par)) 0 ε ε fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  hashed_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => Nat.pos_of_ne_zero fun z => by simpa [show turns = 0 from z] using Lifetime.least) (isPreprocessingArgument planner few sealer rule placings)
end Any

/-! ## Kits that share a commitment -/

namespace Shared
open Keyed.OwnCounts (Planner PublicParameters Par)
open KL.Picked.Shared (Sealer Digests digests Admitted Tries)
open KL.Picked.Kits (kitsError)
open Arch.Shared (Room room home Placings Bit claims)
variable {copies : ℕ} {seatings order kept} (tries : Tries copies order seatings kept) {pp : PublicParameters}
def roomKeys (passes : pp.Passes copies) (bytes : passes.beside.Seal) : RoomKeys (KL.Picked.Shared.own bytes (tries.runs pp passes) (tries.keys pp passes) pp.key passes.standIn).argument (room ·.1) where
  Prover _ := Paths.Indexed Tag
  Verifier ρ := OwnSeal (KL.Picked.Kits.outers bytes) ρ.1
  made keys ρ := ((keys.2 (home passes ρ)).1.2, (keys.2 (home passes ρ)).2.1.2, (keys.1.1.2 ρ.1).1, (keys.1.2.2 ρ.1).1)
  prover name index := (pp.key name, index)
  verifier name own := ⟨(pp.key name, own.1), own.2⟩
def keyed (passes : pp.Passes copies) (bytes : passes.beside.Seal) (placing : Placing room (Arch.Shared.among pp)) : ByKeyAfter 256 (Room pp) pp.Model pp.Safeguards Request Bool pp.Kit :=
  (KL.Picked.Shared.keyed tries passes bytes).moved (placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows) ((roomKeys tries passes bytes).tried (tries.attempt pp passes bytes) order.key)
def named (placings : Placings copies) (pp : PublicParameters) (d : Digests pp) : ByKeyAfter 256 (Room pp) pp.Model pp.Safeguards Request Bool pp.Kit :=
  .ifPasses (KL.Picked.Shared.Takes copies order pp d) fun takes => keyed tries takes.once (d.1 takes.once.toAreKits) (placings pp takes.once)
def scheme (planner : Planner) {asks} (sealer : Sealer asks) (placings : Placings copies) (bit : Bit) : HashedByKey 256 (claims bit) :=
  ByKeyAfter.scheme (C := claims bit) planner.derive (fun pp => (digests copies order sealer pp).asExperimentStep.toCommitAndProve) (fun _ ρ => ρ.1) (named tries placings) (fun pp kit => (pp.kit kit).par.requests) (fun pp kit => (pp.kit kit).par.links) Par.turns
theorem faithful (passes : pp.Passes copies) (bytes) : (roomKeys tries passes bytes).Faithful := by
  let J := passes.beside; let Y := KL.Picked.Kits.outers (J := J) bytes; let P := KL.Picked.Shared.provider bytes (tries.runs pp passes); let I := KL.Picked.Kits.index (J := J) bytes (Keyed.Beside.roomOf pp.key)
  refine faithful_of fun f => ⟨_, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.CommitKeys.index_run (O := Y.ahead P pp.key I) (Keyed.Kits.Outers.Proof.index_run f))).trans (PMF.pure_bind ..)), fun name => ?_⟩
  have same h : I.evaluate h (home passes (room name.1)) = I.evaluate h name := by unfold I KL.Picked.Kits.index; erw [evaluate_bind]; rfl
  exact congrArg (fun made : Paths.Indexed Tag => ((pp.key name, made), (⟨(pp.key name, made.tag, made.sealed), _⟩ : Keyed.Kits.Outers.Own.VerifierKey Y))) (same _)
variable (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer asks) (placings : Placings copies) (bit : Bit) (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Arch.Shared.relation pp).showing (bit pp)) (kept pp))
include even
theorem carried (passes : pp.Passes copies) : ((placings pp passes).moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows).Carries ((Keyed.AsRun.Kits.relation pp).showing (kept pp)) ((Arch.Shared.relation pp).showing (bit pp)) :=
  carries (R := (Keyed.AsRun.Kits.relation pp).showing (kept pp)) (placings pp passes) sharedHolds (fun _ _ => And.right) (even pp passes)
attribute [local irreducible] KL.Picked.Shared.own FallsByKey ByKeyAfter.Hides in
theorem both (d) : FallsByKey (named tries placings pp d) ((Arch.Shared.relation pp).showing (bit pp)) (·.1) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) (fun hash => d ∈ ((digests copies order sealer pp).asExperimentStep.toCommitAndProve.run hash).support)
      KL.Picked.Wins (KL.Picked.Proof.OpensOther KL.Picked.Proof.model) (KL.Picked.Proof.OpensOther KL.Picked.Proof.guard) KL.Picked.Wins ∧
    (named tries placings pp d).Hides ((Arch.Shared.relation pp).showing (bit pp)) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns (2 ^ 56) (2 ^ 64)
      (copies * (9 * Lifetime.turns) / 2 ^ 160 + (Keyed.Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + Lifetime.square / 2 ^ 195) 5 := by
  have a := KL.Picked.Shared.Proof.fallsAt (pp := pp) tries sealer d; have b := KL.Picked.Shared.Proof.hidesAt (pp := pp) tries d
  refine ⟨.ifPasses fun takes => ?_, .ifPasses fun takes => ?_⟩ <;> rw [KL.Picked.Shared.named, ByKeyAfter.ifPasses_pos takes] at a b
  exacts [FallsByKey.moved (group := fun ρ : Room pp => ρ.1) (tried (faithful tries _ _) _ _) (carried placings bit even takes.once) a, ByKeyAfter.Hides.moved (group := fun ρ : Room pp => ρ.1) (tried (faithful tries _ _) _ _) (carried placings bit even takes.once) b]
omit even in
theorem givesKeys {d} (takes : KL.Picked.Shared.Takes copies order pp d) : (named tries placings pp d).argument.GivesKeys := by
  rw [named, ByKeyAfter.ifPasses_pos takes]; exact (Moves.givesKeys _).2 (KL.Picked.Shared.Proof.givesKeys tries takes.once _)
include few
attribute [local irreducible] FallsByKey ByKeyAfter.Hides named in
/-- **Kits that share a commitment**, up to one bit a request. -/
theorem isPreprocessingArgument : let ε a b := kitsError (asks + 4608) (a + b)
    (scheme tries planner sealer placings bit).IsSecure (fun pp d => (named tries placings pp d).simulator) (fun spec par => Admitted copies order sealer (planner.derive spec par)) (fun pp d => (named tries placings pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + Lifetime.square / 2 ^ 195 else 1 := by
  obtain ⟨a, b, c⟩ := soundByKey (made := fun i : _ × _ => named tries placings (planner.derive i.1 i.2)) (R := fun i => (Arch.Shared.relation (planner.derive i.1 i.2)).showing (bit _)) (group := fun _ ρ => ρ.1) (β := kitsError (asks + 4608)) (ε := kitsError (asks + 4608))
    (broughtGame 9) (openGame KL.Picked.Proof.model) (openGame KL.Picked.Proof.guard) (broughtGame 9) (fun i => .step (.of (KL.Picked.Shared.Proof.tested sealer _).queryBound))
    (fun _ d => (both tries sealer placings bit even d).1)
    fun _ => have k := (KL.Picked.Kits.Proof.within (paid := asks + 4608) (by omega) (by omega)).1; have k' := (KL.Picked.Kits.Proof.within (paid := asks + 4608) (a := 0) (Nat.zero_le _) (by omega)).2; ⟨⟨k, k', k'⟩, k⟩
  exact ⟨fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f; have once := takes.once
      ⟨givesKeys tries placings takes f,
        ⟨⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, fun kit => ⟨⟨kit, (0 : Fin _)⟩, rfl⟩⟩, once.turns.1, fun kit => (once.each kit).requests.1⟩⟩, ⟨a, b, c⟩,
    ByKeyAfter.servesAndHides (C := claims bit) (fun pp => (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((KL.Picked.Shared.Proof.tested sealer pp).mono (fun _ => id) (by omega)).queryBound)
      (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Beside.plainError_le le_rfl)) fun _ _ d => (both tries sealer placings bit even d).2⟩
theorem isArgument : let ε a b := kitsError (asks + 4608) (a + b)
    (hashedByKey (scheme tries planner sealer placings bit) (·.par.turns) (fun pp d => (named tries placings pp d).extractor) fun pp d => (named tries placings pp d).simulator).IsSecure (fun spec par => Admitted copies order sealer (planner.derive spec par)) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + Lifetime.square / 2 ^ 195 else 1 :=
  hashedByKey_isSecure (fun _ _ => rfl) (isPreprocessingArgument tries planner few sealer placings bit even)
end Shared

/-! ## Under a pinned root -/

namespace Rooted
open Keyed.OwnRoot (Planner PublicParameters)
open KL.Picked.Root (Sealer Digests digests Admitted Tries rootedError)
open KL.Picked (rootGame)
open Arch.Shared (Room room)
open Arch.Rooted (home Placings Bit claims)
variable {copies : ℕ} {seatings order kept} (papers : KL.Picked.Root.Papers) (tries : Tries copies order seatings kept) {pp : PublicParameters}
def roomKeys (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) : RoomKeys (KL.Picked.Root.own bytes (tries.runs pp passes) (tries.keys pp passes) passes.standIn pp.kits.key).argument (room ·.1) where
  Prover _ := Paths.Indexed Tag
  Verifier ρ := OwnSeal (KL.Picked.Kits.outers bytes.kits) ρ.1 × Tag × Bytes
  made keys ρ := ((keys.2 (home passes ρ)).1.2.2, ((keys.2 (home passes ρ)).2.1.1.2, keys.1.1.2.1 ρ.1, keys.1.2.2 ρ.1), keys.1.1.2.2 ρ.1)
  prover name index := (name, pp.kits.key name, index)
  verifier name own := (⟨(pp.kits.key name, own.1.1), own.1.2⟩, own.2)
def keyed (passes : pp.Passes copies) (bytes : KL.Picked.Root.Seal passes.tree) (placing : Placing room (Arch.Shared.among pp.kits)) : ByKeyAfter 256 (Room pp.kits) pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit :=
  (KL.Picked.Root.keyed tries passes bytes).moved (placing.moves fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) ((roomKeys tries passes bytes).tried (tries.attempt pp passes bytes) order.key)
def named (placings : Placings copies) (pp : PublicParameters) (d : Digests copies pp) : ByKeyAfter 256 (Room pp.kits) pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit :=
  .ifPasses (KL.Picked.Root.Takes order papers pp d) fun takes => keyed tries takes.once (d.1 takes.once).1 (placings pp takes.once)
def scheme (planner : Planner) {asks} (sealer : Sealer copies asks) (placings : Placings copies) (bit : Bit) : HashedByKey 256 (claims bit) :=
  ByKeyAfter.scheme (C := claims bit) planner.derive (fun pp => (digests order papers sealer pp).asExperimentStep.toCommitAndProve) (fun _ ρ => ρ.1) (named papers tries placings) (fun pp kit => (pp.kits.kit kit).par.requests) (fun pp kit => (pp.kits.kit kit).par.links) Keyed.OwnCounts.Par.turns
theorem faithful (passes : pp.Passes copies) (bytes) : (roomKeys tries passes bytes).Faithful := by
  let T := passes.tree; let Y := KL.Picked.Kits.outers (J := T.beside) bytes.kits; let I := KL.Picked.Kits.index (J := T.beside) bytes.kits (KL.Picked.Kits.roomOf pp.kits.key)
  refine faithful_of fun f => ⟨_, (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.CommitKeys.index_run (O := Keyed.Kits.Root.ahead (R := KL.Picked.Root.rooted bytes) (Y := Y) (KL.Picked.Root.twins bytes) (KL.Picked.Root.dealing bytes (tries.runs pp passes)) pp.kits.key I)
    ((CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (Keyed.Indexed.Proof.run_reading ..)).trans (PMF.pure_bind ..))))).trans (PMF.pure_bind ..)), fun name => ?_⟩
  have same h : I.evaluate h (home passes (room name.1)) = I.evaluate h name := by unfold I KL.Picked.Kits.index; erw [evaluate_bind]; rfl
  exact congrArg (fun made : Paths.Indexed Tag => ((name, pp.kits.key name, made), (⟨(pp.kits.key name, made.tag, made.sealed), _⟩ : Keyed.Kits.Outers.Own.VerifierKey Y), _)) (same _)
variable (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : Sealer copies asks) (placings : Placings copies) (bit : Bit) (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Arch.Rooted.relation pp).showing (bit pp)) (kept pp))
include even
theorem carried (passes : pp.Passes copies) : ((placings pp passes).moves fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows).Carries ((Keyed.Joined.UnderRoot.relation pp).showing (kept pp)) ((Arch.Rooted.relation pp).showing (bit pp)) :=
  carries (R := (Keyed.Joined.UnderRoot.relation pp).showing (kept pp)) (placings pp passes) rootedHolds (fun _ _ => And.right) (even pp passes)
attribute [local irreducible] KL.Picked.Root.own FallsByKey ByKeyAfter.Hides in
theorem both (d) : FallsByKey (named papers tries placings pp d) ((Arch.Rooted.relation pp).showing (bit pp)) (·.1) (8 + 9) 192 (2 ^ 53 + 2 ^ 47) (fun hash => d ∈ ((digests order papers sealer pp).asExperimentStep.toCommitAndProve.run hash).support)
      KL.Picked.RootWins KL.Picked.Root.OpensOtherRows (KL.Picked.Proof.OpensOther KL.Picked.Proof.guard) KL.Picked.RootWins ∧
    (named papers tries placings pp d).Hides ((Arch.Rooted.relation pp).showing (bit pp)) (·.1) (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns (2 ^ 56) (2 ^ 64)
      (Keyed.Ring.plainError copies + Lifetime.square / 2 ^ 195) 7 := by
  have a := KL.Picked.Root.Proof.fallsAt (pp := pp) (papers := papers) tries sealer d; have b := KL.Picked.Root.Proof.hidesAt (pp := pp) (papers := papers) tries d
  refine ⟨.ifPasses fun takes => ?_, .ifPasses fun takes => ?_⟩ <;> rw [KL.Picked.Root.ifTaken, ByKeyAfter.ifPasses_pos takes] at a b
  exacts [FallsByKey.moved (group := fun ρ : Room pp.kits => ρ.1) (tried (faithful tries _ _) _ _) (carried placings bit even takes.once) a, ByKeyAfter.Hides.moved (group := fun ρ : Room pp.kits => ρ.1) (tried (faithful tries _ _) _ _) (carried placings bit even takes.once) b]
omit even in
theorem givesKeys {d} (takes : KL.Picked.Root.Takes order papers pp d) : (named papers tries placings pp d).argument.GivesKeys := by
  rw [named, ByKeyAfter.ifPasses_pos takes]; exact (Moves.givesKeys _).2 (KL.Picked.Root.Proof.givesKeys tries takes.once _)
include few
attribute [local irreducible] FallsByKey ByKeyAfter.Hides named in
/-- **The same under a pinned root**, at about twice the error. -/
theorem isPreprocessingArgument : let ε a b := rootedError (asks + 10784) (a + b)
    (scheme papers tries planner sealer placings bit).IsSecure (fun pp d => (named papers tries placings pp d).simulator) (fun spec par => Admitted order papers sealer (planner.derive spec par)) (fun pp d => (named papers tries placings pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 := by
  obtain ⟨a, b, c⟩ := soundByKey (made := fun i : _ × _ => named papers tries placings (planner.derive i.1 i.2)) (R := fun i => (Arch.Rooted.relation (planner.derive i.1 i.2)).showing (bit _)) (group := fun _ ρ => ρ.1) (β := rootedError (asks + 10784)) (ε := rootedError (asks + 10784))
    (rootGame 9) (openGame KL.Picked.Root.Proof.opening) (openGame KL.Picked.Proof.guard) (rootGame 9) (fun i => .step (.of (KL.Picked.Root.Proof.tested sealer _).queryBound))
    (fun _ d => (both papers tries sealer placings bit even d).1)
    fun _ => have k := (KL.Picked.Root.Proof.within (paid := asks + 10784) (by omega) (by omega)).1; have k' := (KL.Picked.Root.Proof.within (paid := asks + 10784) (a := 0) (Nat.zero_le _) (by omega)).2; ⟨⟨k, k', k'⟩, k⟩
  exact ⟨fun _ _ f => ⟨_, (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..), fun yes => have takes := yes f; have once := takes.once
      ⟨givesKeys papers tries placings takes f,
        ⟨⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, fun kit => ⟨⟨kit, (0 : Fin _)⟩, rfl⟩⟩, once.turns.1, fun kit => (once.each kit).requests.1⟩⟩, ⟨a, b, c⟩,
    ByKeyAfter.servesAndHides (C := claims bit) (fun pp => (RandomizedOracleAlgorithm.queryBound_toCommitAndProve ..).2 ((KL.Picked.Root.Proof.tested sealer pp).mono (fun _ => id) (by omega)).queryBound)
      (le_of_eq_of_le (add_right_comm ..) (add_le_add Keyed.Ring.plainError_le le_rfl)) fun _ _ d => (both papers tries sealer placings bit even d).2⟩
theorem isArgument : let ε a b := rootedError (asks + 10784) (a + b)
    (hashedByKey (scheme papers tries planner sealer placings bit) (·.par.turns) (fun pp d => (named papers tries placings pp d).extractor) fun pp d => (named papers tries placings pp d).simulator).IsSecure (fun spec par => Admitted order papers sealer (planner.derive spec par)) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 :=
  hashedByKey_isSecure (fun _ _ => rfl) (isPreprocessingArgument papers tries planner few sealer placings bit even)
end Rooted
end KL.Arch.Picked
