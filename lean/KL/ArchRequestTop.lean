-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRequestTop.lean: the single theorem of KL/FinalTop and KL/KeyedGRunTop with one verifier key for each room. A request carries its score and bits; the verifier refuses a score or temperature that the room's files don't list, and each request has its bits. The proof names its places. The errors are those of KL/FinalTop.
Limits. Those at the heads of KL/FinalTop and KL/KeyedGRunTop hold, but that keys name places and class and that bits are optional. All revealed bits come as one number.
The places follow room, request and a fresh draw by a public law, not the secrets, other clients or earlier requests; they show. No program is tied to that law. Ties to klv: KL/ArchRequestTies. No size is stated.
Definitions: KL/ArchRequest (the step), ArchRequestScheme (request, relation, schemes). -/
import KL.ArchRequestSecure
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.Top
open KL.Klv hiding turns
open KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open KL.Arch.Proof
open Quick.Run (L)
variable [Lifetime]

/-! ## The single theorem -/

/-- **One setup, one key**, for every planner, all rules and every law of the places. -/
theorem isPreprocessingArgument (planner : Keyed.OneSetup.Planner) (rules : Keyed.OneSetup.Rules) (placings) : let scheme := OneSetup.scheme planner rules placings; let named := OneSetup.named rules placings
    scheme.IsSecure (fun spec par => Keyed.Once.OneSetup.Passes (scheme.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Named.scheme_isSecure (C := OneSetup.claims OneSetup.alone) (fun _ _ => Named.ifPasses_secure fun passes => setupSecure (Keyed.Once.OneSetup.Proof.secure passes _))
    fun _ _ passes => ⟨(Named.ifPasses_givesKeys fun _ => (Moves.givesKeys _).2 Keyed.Once.OneSetup.Proof.givesKeys).2 passes, ⟨()⟩, passes.requests.1⟩
/-- **Rooms**: one key for each room. -/
theorem isPreprocessingArgument_forRooms (planner : Keyed.Rooms.Planner) (rule : Keyed.Rooms.Rule) (placings) : let named := Rooms.named rule placings
    (Rooms.scheme planner rule placings).IsSecure (fun spec par => Keyed.Once.Rooms.Passes (planner.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Named.scheme_isSecure (C := Rooms.claims Rooms.alone) (fun _ _ => Named.ifPasses_secure fun passes => roomsSecure (Keyed.Once.Rooms.Proof.secure passes _))
    fun _ _ passes => ⟨(Named.ifPasses_givesKeys fun _ => (Moves.givesKeys _).2 (Keyed.Once.Rooms.Proof.givesKeys _ _)).2 passes, ⟨(0 : Fin _)⟩, passes.requests.1⟩
/-- **Kits**: one key for each room of each kit, and each kit's spec has its own list. -/
theorem isPreprocessingArgument_forKits {copies : ℕ} (planner : Keyed.SeveralKits.Planner) (rule : Keyed.SeveralKits.Rule copies) (placings) : let named := Kits.named rule placings
    (Kits.scheme planner rule placings).IsSecure (fun spec par => Keyed.Once.Kits.Passes copies (planner.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 :=
  Named.scheme_isSecure (C := Kits.claims) (fun _ _ => Named.ifPasses_secure fun passes => kitsSecure (Keyed.Once.Kits.secure passes _))
    fun _ _ passes => ⟨(Named.ifPasses_givesKeys fun _ => (Moves.givesKeys _).2 Keyed.Kits.Outers.Proof.givesKeys).2 passes, ⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, (passes.each 0).requests.1⟩
/-- **Kits that share a commitment.** A room's key holds the seals of the rooms that may run for it. The bit of a try is the same at all places that may be drawn, which can always be met (bitsExist in KL/ArchRequestMet). -/
theorem isPreprocessingArgument_forSharedCommitments {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) (planner : Keyed.OwnCounts.Planner) (placings : Shared.Placings copies) (bit : Shared.Bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Shared.relation pp).showing (bit pp)) (kept pp)) :
    let scheme := Shared.scheme provider planner placings bit; let named := Shared.named provider placings
    let Admits spec par := Keyed.InOrder.OwnCounts.Passes copies order (planner.derive spec par); let E pp := (named pp).extractor; let S pp := (named pp).simulator; let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1
    scheme.IsSecure Admits E S 0 ε ε ζ ∧ scheme.IsSecureCounting Admits E S 0 ε ε ζ := by
  intro scheme named Admits E S ε ζ
  have each (pp : Keyed.OwnCounts.PublicParameters) : (named pp).Secure ((Shared.relation pp).showing (bit pp)) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns 0 ε ε ζ :=
    NamedByKey.ifPasses_secure fun passes => sharedSecure (even pp passes.once) (Keyed.Joined.WithKeys.Proof.secure provider passes)
  have keys (pp : Keyed.OwnCounts.PublicParameters) (passes : Keyed.InOrder.OwnCounts.Passes copies order pp) : (named pp).argument.GivesKeys :=
    (NamedByKey.ifPasses_givesKeys (keyed := fun p => Shared.keyed provider p.once (placings pp p.once)) fun p => (Moves.givesKeys _).2 (Keyed.Joined.WithKeys.Proof.givesKeys provider p.once)).2 passes
  have secure : scheme.IsSecure Admits E S 0 ε ε ζ := fun spec par => ⟨each _, fun passes => ⟨keys _ passes, ⟨⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, fun kit => ⟨⟨kit, (0 : Fin _)⟩, rfl⟩⟩, passes.once.turns.1, fun kit => (passes.once.each kit).requests.1⟩⟩
  exact ⟨secure, secure.counting⟩
/-- **The same under a pinned root.** -/
theorem isPreprocessingArgument_underAPinnedRoot {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept) (planner : Keyed.OwnRoot.Planner) (placings : Rooted.Placings copies) (bit : Rooted.Bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Rooted.relation pp).showing (bit pp)) (kept pp)) :
    let scheme := Rooted.scheme provider planner placings bit; let named := Rooted.named provider placings
    let Admits spec par := Keyed.Joined.UnderRoot.Passes copies order (planner.derive spec par); let E pp := (named pp).extractor; let S pp := (named pp).simulator; let ε a b := Keyed.UnderRoot.Pinned.rootError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1
    scheme.IsSecure Admits E S 0 ε ε ζ ∧ scheme.IsSecureCounting Admits E S 0 ε ε ζ := by
  intro scheme named Admits E S ε ζ
  have each (pp : Keyed.OwnRoot.PublicParameters) : (named pp).Secure ((Rooted.relation pp).showing (bit pp)) (·.1) (fun kit => (pp.kits.kit kit).par.requests) (fun kit => (pp.kits.kit kit).par.links) pp.par.turns 0 ε ε ζ :=
    NamedByKey.ifPasses_secure fun passes => rootedSecure (even pp passes.once) (Keyed.Joined.UnderRoot.WithKeys.Proof.secure provider passes)
  have keys (pp : Keyed.OwnRoot.PublicParameters) (passes : Keyed.Joined.UnderRoot.Passes copies order pp) : (named pp).argument.GivesKeys :=
    (NamedByKey.ifPasses_givesKeys (keyed := fun p => Rooted.keyed provider p.once (placings pp p.once)) fun p => (Moves.givesKeys _).2 (Keyed.Joined.UnderRoot.WithKeys.Proof.givesKeys provider p.once)).2 passes
  have secure : scheme.IsSecure Admits E S 0 ε ε ζ := fun spec par => ⟨each _, fun passes => ⟨keys _ passes, ⟨⟨⟨(0 : Fin _), (0 : Fin _)⟩⟩, fun kit => ⟨⟨kit, (0 : Fin _)⟩, rfl⟩⟩, passes.once.turns.1, fun kit => (passes.once.each kit).requests.1⟩⟩
  exact ⟨secure, secure.counting⟩
/-- **No bound of 32 keys.** A key is the number of its setup. -/
theorem isPreprocessingArgument_forAnyKeys (planner : Keyed.Any.Planner) (rule : Keyed.Any.Rule) (placings) : let named := Any.named rule placings
    (Any.scheme planner rule placings).IsSecure (fun spec par => Keyed.Once.Any.Passes (planner.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Named.scheme_isSecure (C := Any.claims Any.alone) (fun _ _ => Named.ifPasses_secure fun passes => anySecure (Keyed.Once.Any.Proof.secure passes _))
    fun _ _ passes => ⟨(Named.ifPasses_givesKeys fun _ => (Moves.givesKeys _).2 (Keyed.Once.Any.Proof.givesKeys _ _)).2 passes, ⟨Keyed.Any.PublicParameters.base _⟩, passes.requests.1⟩

/-! ## For the prover of KL/KeyedGRunTop: drawn tables, keys, fillers, a drawn slot, and here drawn places -/

theorem asRun (planner : Keyed.OneSetup.Planner) {seatings} (runs : Keyed.AsRun.OneSetup.Runs seatings) (placings) : let named := OneSetup.namedAsRun runs placings
    (OneSetup.schemeAsRun planner runs placings).IsSecure (fun spec par => Keyed.Once.OneSetup.Passes ⟨planner spec par, spec, par⟩) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  Named.scheme_isSecure (C := OneSetup.claims OneSetup.among) (fun _ _ => Named.ifPasses_secure fun passes => setupSecureAsRun (Keyed.AsRun.OneSetup.Proof.secure passes _))
    fun _ _ passes => ⟨(Named.ifPasses_givesKeys fun _ => (Moves.givesKeys _).2 Keyed.AsRun.OneSetup.Proof.givesKeys).2 passes, ⟨()⟩, passes.requests.1⟩
theorem asRun_forRooms (planner : Keyed.Rooms.Planner) {seatings} (runs : Keyed.AsRun.Rooms.Runs seatings) (placings) : let named := Rooms.namedAsRun runs placings
    (Rooms.schemeAsRun planner runs placings).IsSecure (fun spec par => Keyed.Once.Rooms.Passes (planner.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  Named.scheme_isSecure (C := Rooms.claims Rooms.among) (fun _ _ => Named.ifPasses_secure fun passes => roomsSecureAsRun (Keyed.AsRun.Rooms.Proof.secure passes _))
    fun _ _ passes => ⟨(Named.ifPasses_givesKeys fun _ => (Moves.givesKeys _).2 Keyed.AsRun.Rooms.Proof.givesKeys).2 passes, ⟨(0 : Fin _)⟩, passes.requests.1⟩
theorem asRun_forAnyKeys (planner : Keyed.Any.Planner) {seatings} (runs : Keyed.AsRun.Any.Runs seatings) (placings) : let named := Any.namedAsRun runs placings
    (Any.schemeAsRun planner runs placings).IsSecure (fun spec par => Keyed.Once.Any.Passes (planner.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  Named.scheme_isSecure (C := Any.claims Any.among) (fun _ _ => Named.ifPasses_secure fun passes => anySecureAsRun (Keyed.AsRun.Any.Proof.secure passes _))
    fun _ _ passes => ⟨(Named.ifPasses_givesKeys fun _ => (Moves.givesKeys _).2 Keyed.AsRun.Any.Proof.givesKeys).2 passes, ⟨Keyed.Any.PublicParameters.base _⟩, passes.requests.1⟩
end KL.Arch.Top
