-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchSharedTop.lean: batches for kits that share a commitment, and under a pinned root, in the definition of KL/ArchBatch. The errors are those of the single theorems.
Limits. Those at the heads of KL/ArchBatchTop, KL/KeyedGJoinedTop, KL/KeyedGRunKitsKeysJoined and KL/KeyedRootKeysTop, but that a proof holds one request. A batch lies in one room of one kit. Here the simulator is told the law's whole table of places, each with a bit: whether the first program's try was kept. The bits of a batch are equal (oneBit); the tops that declare the sizes and one bit are in KL/ArchBatchSizes.
The bit follows the secrets and all requests of the batch, also those of honest clients. Under a root a link is checked by the clients whose proofs stand on it. No program is tied to this prover. -/
import KL.ArchBatchShared
import KL.ArchBatchKitsKeysTried
import KL.ArchBatchRootTried
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open KL.Keyed.InBatches (Asked)
open Keyed.InOrder.OwnCounts (Order)
open Arch.Shared (Room room)
variable [Lifetime] {copies : ℕ} {order : Order}
/-- Drawn tables, with all draws from keys that the kits share. -/
def Shared.fromKeys {kept} (provider : Keyed.InBatches.Joined.WithKeys.Provider copies order kept) (pp : Keyed.OwnCounts.PublicParameters) (passes : pp.Passes copies) : Shared.Steps pp :=
  ⟨Keyed.InBatches.Joined.WithKeys.keyed provider passes, Keyed.InBatches.Joined.WithKeys.roomKeys provider passes⟩
namespace Rooted
open Keyed.OwnRoot (PublicParameters Planner)
open Keyed.InBatches.UnderRoot (Bit Provider)
abbrev Placings (copies : ℕ) : Type := ∀ pp : PublicParameters, pp.Passes copies → Placing (room (pp := pp.kits))
variable {kept : Bit} (provider : Provider copies order kept) (placings : Placings copies)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) : BatchedByKey 256 (Room pp.kits) pp.Model pp.kits.Safeguards Request (List (pp.kits.Place × Bool)) pp.kits.Kit :=
  (Keyed.InBatches.UnderRoot.keyed provider passes).moved ((placings pp passes).seats fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) (Keyed.InBatches.UnderRoot.roomKeys provider passes)
def named (pp : PublicParameters) : BatchedByKey 256 (Room pp.kits) pp.Model pp.kits.Safeguards Request (List (pp.kits.Place × Bool)) pp.kits.Kit :=
  .ifPasses (Keyed.Joined.UnderRoot.Passes copies order pp) fun passes => keyed provider placings passes.once
def claims : Claims := { Keyed.OwnRoot.claims with Key pp := Room pp.kits, Request _ := Request, Shown _ := Unit, relation := Arch.Rooted.relation }
variable (kept) in
/-- As Shared.onBatches. -/
def onBatches : (CommitAndProve.Architecture.FromKeyed.claims claims).OnBatches where
  Told pp := List (pp.kits.Place × Bool)
  Content _ := _
  room pp ρ l := ∃ passes, (placings pp passes).takes (fun place => (pp.kits.kit place.1).Admitted place.2) ρ l
  shown pp ρ data l := if passes : pp.Passes copies then (List.range ((placings pp passes).draws ρ l + 1)).map fun r => let place := (placings pp passes).place ρ l r; (place, kept pp place (data none) (data (some (0 : Fin 1))) (l.map asked)) else []
  content _ := content
def scheme (planner : Planner) : CommitAndProve.Architecture.WithBatches 256 (onBatches kept placings) :=
  CommitAndProve.Architecture.FromKeyed.byKeyInBatches _ planner.derive (fun _ ρ => ρ.1) (named provider placings) (fun pp kit => (pp.kits.kit kit).par.requests) (fun pp kit => (pp.kits.kit kit).par.links) (·.par.turns)
open Keyed.InBatches.UnderRoot Keyed.UnderRoot.Pinned in
theorem secure (planner : Planner) {price} (keys : ∀ pp passes, Keyed.InBatches.OnTree.price (provider.keys pp passes) = price) :
    (scheme provider placings planner).IsSecure (fun spec par => Keyed.Joined.UnderRoot.Passes copies order (planner.derive spec par)) 0 (fun a b => rootError (a + b)) (fun a b => rootError (a + b))
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + price else 1 := by
  have le a b : indexedError (a + b) ≤ rootError (a + b) := (le_mul_of_one_le_left' one_le_two).trans (le_add_right (by generalize a + b = q; unfold indexedError collisionError; gcongr <;> omega))
  have each pp (passes : Keyed.Joined.UnderRoot.Passes copies order pp) := moved (R := Keyed.InBatches.UnderRoot.relation pp) (R' := Arch.Rooted.relation pp) (placing := placings pp passes.once) (allows := fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) (group := fun ρ => ρ.1)
    (Admits := fun place => (pp.kits.kit place.1).Admitted place.2) (faithful provider passes.once) (fun _ _ _ _ => and_congr_right fun a => forall₂_congr fun _ _ => Arch.Proof.holds_iff.trans (and_iff_right a))
    (keys pp passes.once ▸ Keyed.InBatches.UnderRoot.secure provider passes) (blind provider passes.once) ((places provider passes.once).imp (Keyed.Rooms.Proof.more le) (Keyed.Rooms.Proof.more le))
  refine CommitAndProve.Architecture.FromKeyed.byKeyInBatches_isSecure (fun _ _ => BatchedByKey.ifPasses_secure fun passes => ?_) (fun _ _ => BatchedByKey.ifPasses_onLinks fun passes => (each _ passes).2)
    fun _ _ passes => ⟨BatchedByKey.ifPasses_givesKeys (fun p => (Moves.givesKeys _).2 (givesKeys provider p.once)) passes, ⟨⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, fun kit => ⟨⟨kit, (0 : Fin _)⟩, rfl⟩⟩, passes.once.turns.1, fun kit => (passes.once.each kit).requests.1⟩
  simp only [onBatches, dif_pos passes.once, exists_prop_of_true passes.once]; exact (each _ passes).1
end Rooted
omit [Lifetime] in
theorem Proof.tried {Key W S Group R} {X : BatchedByKey 256 Key W S Asked Unit Group} {T : X.batching.Try R} {next} (k : X.batching.HasParts) : (X.inOrder T next).batching.HasParts :=
  ⟨fun π => let ⟨shared, own, e⟩ := k.1 π.2; ⟨(π.1, shared), own, congrArg (π.1, ·) e⟩, k.2.map fun spare shared => spare shared.2⟩

/-! ## Kits that share a commitment -/

open Keyed.InBatches.Joined in
/-- **Batches for kits that share a commitment**, for every planner, order of tries, bit, provider and law of the places. -/
theorem isSecure_forSharedCommitments {kept} (provider : Provider copies order kept) (planner : Keyed.OwnCounts.Planner) (placings) :
    (Shared.scheme order (Shared.fresh provider) placings kept planner).IsSecure (fun spec par => Keyed.InOrder.OwnCounts.Passes copies order (planner.derive spec par)) 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 :=
  Shared.secure planner fun _ passes => ⟨secure provider passes, blind provider _, places provider _, faithful provider _, givesKeys provider _⟩
open Keyed.InBatches.Joined.WithKeys in
/-- **With all draws from keys that the kits share.** Keys add turns^2 / 2^195. -/
theorem isSecure_forSharedCommitments_fromKeys {kept} (provider : Provider copies order kept) (planner : Keyed.OwnCounts.Planner) (placings) :
    (Shared.scheme order (Shared.fromKeys provider) placings kept planner).IsSecure (fun spec par => Keyed.InOrder.OwnCounts.Passes copies order (planner.derive spec par)) 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1 :=
  Shared.secure planner fun _ passes => ⟨secure provider passes, blind provider _, places provider _, faithful provider _, givesKeys provider _⟩

/-! ## Under a pinned root -/

/-- **The same under a pinned root**, with fresh draws, and with all draws from keys. -/
theorem isSecure_underAPinnedRoot {kept} (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) (planner : Keyed.OwnRoot.Planner) (placings) :
    let X := Rooted.scheme provider placings planner; let Admits spec par := Keyed.Joined.UnderRoot.Passes copies order (planner.derive spec par); let ε a b := Keyed.UnderRoot.Pinned.rootError (a + b)
    ((∀ pp passes, provider.keys pp passes = none) → X.IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 else 1) ∧
    ((∀ pp passes, (provider.keys pp passes).isSome) → X.IsSecure Admits 0 ε ε fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1) :=
  ⟨fun fresh => by have k := Rooted.secure provider placings planner (price := 0) fun pp passes => by rw [fresh]; rfl
                   rwa [add_zero] at k,
    fun keyed => Rooted.secure provider placings planner fun pp passes => by obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (keyed pp passes); rw [e]; rfl⟩

/-! ## One client, a client's check, and not empty -/

/-- **One client**, as InBatches.oneClient, with places and bits declared as shown. -/
theorem oneClient_forKits {α β ε ζ} :
    (∀ {kept} (provider : Keyed.InBatches.Joined.Provider copies order kept) placings planner Admits, let X := Shared.scheme order (Shared.fresh provider) placings kept planner; X.IsSecure Admits α β ε ζ → ∃ spare, (X.alone spare).IsSecure Admits α β ε ζ) ∧
    (∀ {kept} (provider : Keyed.InBatches.Joined.WithKeys.Provider copies order kept) placings planner Admits, let X := Shared.scheme order (Shared.fromKeys provider) placings kept planner; X.IsSecure Admits α β ε ζ → ∃ spare, (X.alone spare).IsSecure Admits α β ε ζ) ∧
    ∀ {kept} (provider : Keyed.InBatches.UnderRoot.Provider copies order kept) placings planner Admits, let X := Rooted.scheme provider placings planner; X.IsSecure Admits α β ε ζ → ∃ spare, (X.alone spare).IsSecure Admits α β ε ζ :=
  ⟨fun provider _ planner _ => Shared.oneClient planner fun pp passes => Proof.tried (X := Keyed.InBatches.Joined.own passes (provider.rules pp passes)) ⟨fun π => ⟨(π.1, ⟨π.2.names, π.2.safeguardNames, π.2.batch⟩), (π.2.client, π.2.evidence), rfl⟩, ⟨fun _ => ([], [])⟩⟩,
    fun provider _ planner _ => Shared.oneClient planner fun pp passes => Proof.tried (X := Keyed.InBatches.Joined.WithKeys.own passes (provider.rules pp passes) (provider.keys pp passes)) ⟨fun π => ⟨(π.1, ⟨π.2.names, π.2.safeguardNames, π.2.batch⟩), (π.2.client, π.2.evidence), rfl⟩, ⟨fun _ => ([], [])⟩⟩,
    fun provider placings _ _ secure => have k pp : (Rooted.named provider placings pp).batching.HasParts := BatchedByKey.ifPasses_hasParts fun p => Proof.parts (Proof.tried (X := Keyed.InBatches.UnderRoot.own p.once (provider.runs pp p.once) (provider.keys pp p.once))
        ⟨fun π => ⟨(π.1, ⟨π.2.names, π.2.safeguardNames, π.2.batch⟩), (π.2.client, π.2.evidence), rfl⟩, ⟨fun _ => ([], [])⟩⟩)
      ⟨fun pp => (k pp).2.some, secure.alone _ fun pp => (k pp).1⟩⟩
/-- **There are rules for the places**, without a draw, under which a room takes each batch that some of its places admit; and providers, with fresh draws and with keys, whose bit keeps each try that has tables. That tries are kept: KL/ArchBatchMet. -/
theorem notEmpty_forKits :
    (∃ placings : Shared.Placings copies, (∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ kept (pp : Keyed.OwnCounts.PublicParameters) (_ : pp.Passes copies) place l, (pp.kit place.1).Admitted place.2 (l.map fun x => Keyed.alone x.score x.below) → (Shared.onBatches placings kept).room pp (room place) l) ∧
    (∃ placings : Rooted.Placings copies, (∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ kept (pp : Keyed.OwnRoot.PublicParameters) (_ : pp.Passes copies) place l, (pp.kits.kit place.1).Admitted place.2 (l.map fun x => Keyed.alone x.score x.below) → (Rooted.onBatches kept placings).room pp (room place) l) ∧
    (∃ count rules, let kept := Keyed.InBatches.Joined.ownTables (copies := copies) order (count := count) rules; Nonempty (Keyed.InBatches.Joined.Provider copies order kept) ∧ Nonempty (Keyed.InBatches.Joined.WithKeys.Provider copies order kept)) ∧
    ∃ runs, ∃ fresh keyed : Keyed.InBatches.UnderRoot.Provider copies order (Keyed.InBatches.UnderRoot.ownTables (copies := copies) order runs), ∀ pp passes, fresh.keys pp passes = none ∧ (keyed.keys pp passes).isSome := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · choose placings rule k using fun (pp : Keyed.OwnCounts.PublicParameters) (passes : pp.Passes copies) => placed (room := room (pp := pp)) (fun ρ => ⟨(Arch.Shared.home passes ρ).1, rfl⟩) fun place => (pp.kit place.1).Admitted place.2
    exact ⟨placings, rule, fun _ pp passes place l y => ⟨passes, k pp passes place l y⟩⟩
  · choose placings rule k using fun (pp : Keyed.OwnRoot.PublicParameters) (passes : pp.Passes copies) => placed (room := room (pp := pp.kits)) (fun ρ => ⟨(Arch.Rooted.home passes ρ).1, rfl⟩) fun place => (pp.kits.kit place.1).Admitted place.2
    exact ⟨placings, rule, fun _ pp passes place l y => ⟨passes, k pp passes place l y⟩⟩
  · obtain ⟨rule⟩ := Keyed.OwnCounts.Proof.rulesExist (copies := copies)
    exact ⟨0, fun pp passes _ => rule pp passes, ⟨Keyed.InBatches.Joined.keeping order _⟩, ⟨Keyed.InBatches.Joined.WithKeys.keeping order _ fun _ _ => .sample _ (fun _ => []) fun _ => []⟩⟩
  · obtain ⟨runs⟩ := Keyed.InBatches.UnderRoot.rulesExist (copies := copies)
    exact ⟨runs, Keyed.InBatches.UnderRoot.keeping order runs fun _ _ => none, Keyed.InBatches.UnderRoot.keeping order runs fun _ _ => some (.sample _ (fun _ => []) fun _ => []), fun _ _ => ⟨rfl, rfl⟩⟩
/-- **A client's check is that of the single theorem for kits**, under the key of the batch's places and the request's score; the commit keys are the same. For fresh steps below tries and rooms; the finished schemes: KL/ArchBatchTies. -/
theorem sameCheck_forKits {pp : Keyed.OwnCounts.PublicParameters} (passes : pp.Passes copies) {count} (rules : Fin (count + 1) → Keyed.Beside.Rule passes.beside) (below : Keyed.Joined.Below passes) (f) :
    let A := Keyed.InBatches.Joined.own passes rules; let B := below.own
    ∃ keys keys', A.argument.index.run f = .pure (some keys) ∧ B.argument.index.run f = .pure (some keys') ∧ keys.1 = keys'.1 ∧ ∀ place (x : Request) c c' π,
      A.argument.verify (keys.2 place).2 c c' (asked x) π = B.argument.verify (keys'.2 (place, x.score)).2 c c' x.below π ∧ ∀ link, A.linking.verifyOn (keys.2 place).2 c c' link (asked x) π = B.linking.verifyOn (keys'.2 (place, x.score)).2 c c' link x.below π := by
  let J := passes.beside; let Y := Keyed.Beside.outers J
  have run {Key} (key : Key → Y.seals.Place × ℕ) P I := (CommitAndProve.run_bind f (Y.ahead P key I).argument.index fun below => .pure (below.map (Keyed.Kits.Outers.Own.keys Y P key I))).trans
    ((congrArg (PMF.bind · _) (Keyed.CommitKeys.index_run (O := Y.ahead P key I) (Keyed.Kits.Outers.Proof.index_run f))).trans (PMF.pure_bind ..))
  refine ⟨_, _, run .., run .., rfl, fun place x c c' π => ?_⟩
  have e : (Keyed.Beside.index J (Keyed.Beside.roomOf (Keyed.InBatches.Kits.zero id))).evaluate (endRule.on f) place = (Keyed.Joined.index passes).evaluate (endRule.on f) (place, x.score) := by
    simp only [Keyed.Beside.index, evaluate_bind, evaluate_pure]; rfl
  exact ⟨congrArg (fun made : Paths.Indexed Tag => below.own.argument.verify ⟨((place, x.score), made.tag, made.sealed), _⟩ c c' x.below π) e,
    fun link => congrArg (fun made : Paths.Indexed Tag => below.own.linking.verifyOn ⟨((place, x.score), made.tag, made.sealed), _⟩ c c' link x.below π) e⟩
end KL.Arch.InBatches
