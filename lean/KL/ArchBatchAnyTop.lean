-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchAnyTop.lean: batches with no bound of 32 keys, in the definition of KL/ArchBatch. A key is the number of its setup. The prover indexes for each batch, the shared part brings tag and seal, and each client checks them first. The errors are those of the single theorem.
Limits. Those at the head of KL/ArchBatchTop, and those of KL.Arch.Top.isPreprocessingArgument_forAnyKeys. -/
import KL.ArchBatchTop
import KL.ArchBatchAnyFiles
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open CommitAndProve (BatchOf)
open CommitAndProve.Architecture.FromKeyed (byKeyInBatches_isSecure)
open KL.Keyed.InBatches (Asked proofFor)
open Lifetime (turns)
variable [Lifetime]
namespace Any
open Keyed.Any (PublicParameters Planner)
open Keyed.InBatches.Any (Serving)
abbrev Placings : Type := ∀ pp : PublicParameters, pp.Passes → Placing fun mode : pp.Mode => mode.1
abbrev Providers : Type 1 := ∀ (pp : PublicParameters) (passes : pp.Passes), Serving passes
def byRule (rule : Keyed.Any.Rule) : Providers := fun pp passes => Keyed.Once.Any.serving passes (rule pp passes)
structure Run {pp : PublicParameters} (passes : pp.Passes) where
  count : ℕ
  rules : Fin (count + 1) → passes.Rule
  keys : KeyPlan (Keyed.Turn (Keyed.Late.Any.Tagged passes.keys) pp.Weights pp.Safeguard)
def fromKeys (runs : ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes) : Providers := fun pp passes => Keyed.InBatches.Any.Proof.drawn (runs pp passes).rules (runs pp passes).keys
variable {pp : PublicParameters}
/-- Prover and verifier key are the number of the setup alone. -/
def roomKeys (passes : pp.Passes) (provider : Serving passes) : RoomKeys (Keyed.InBatches.Any.keyed passes provider).byKey.argument (·.1) := ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => name, fun name _ => name⟩
def keyed (passes : pp.Passes) (provider : Serving passes) (placing : Placing fun mode : pp.Mode => mode.1) : BatchedByKey 256 pp.Name pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  (Keyed.InBatches.Any.keyed passes provider).byKey.moved (placing.seats fun ρ => (pp.publicFiles ρ).allows) (roomKeys passes provider)
variable (providers : Providers) (placings : Placings)
def named (pp : PublicParameters) : BatchedByKey 256 pp.Name pp.Weights pp.Safeguard Request (List (pp.Mode × Unit)) Unit :=
  .ifPasses (Keyed.Once.Any.Passes pp) fun passes => keyed passes.toPasses (providers pp passes.toPasses) (placings pp passes.toPasses)
def onBatches : (CommitAndProve.Architecture.FromKeyed.claims (Arch.Any.claims Arch.Any.alone)).OnBatches where
  Told pp := List (pp.Mode × Unit)
  Content _ := _
  room pp ρ l := ∃ passes, (placings pp passes).takes pp.Admitted ρ l
  shown pp ρ _ l := if passes : pp.Passes then (List.range ((placings pp passes).draws ρ l + 1)).map fun r => ((placings pp passes).place ρ l r, ()) else []
  content _ := content
def scheme (planner : Planner) : CommitAndProve.Architecture.WithBatches 256 (onBatches placings) :=
  CommitAndProve.Architecture.FromKeyed.byKeyInBatches _ planner.derive (fun _ _ => ()) (named providers placings) (fun pp _ => pp.par.requests) (fun pp _ => pp.par.links) fun _ => turns
end Any
namespace Proof
omit [Lifetime] in
open Keyed Keyed.InBatches in
theorem sameLate {M Mode W S Room : Type} {modes : Modes M W S ℕ} {place : Mode × Tag → M} {Y : Paths.Outer (Indexed.paired modes place)} {part Fits P P' model safeguard inner count}
    {room : Mode → Room} {allows Takes} {placing : Placing room} {other : Arch.Placing room Takes} : let key (name : Mode × Fin 42) : Mode × ℕ := (name.1, name.2)
    ∀ sim, Same ((InBatches.Late.batched Y part Fits P id model safeguard inner count).byKey.moved (placing.seats allows) ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => name, fun name _ => name⟩)
      (((Once.late Y part Fits P' key).named (Keyed.Late.extractor Y.inner part Fits _ key model safeguard) sim).moved (other.moves allows) ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => key name, fun name _ => key name⟩) := fun _ =>
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨heq_of_eq (by
    simp only [BatchedByKey.moved, Named.moved, Moves.argument, Batched.byKey, InBatches.Late.batched, CommitKeys.batched, CommitKeys.named, CommitKeys.argument, InBatches.Late.argumentBy, Keyed.Late.argumentBy, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl),
    .rfl, .rfl, .rfl, .rfl⟩, .rfl, .rfl, .rfl, .rfl, .rfl⟩
theorem forAnyKeys {providers : Any.Providers} {placings ζ} (planner : Keyed.Any.Planner) (k : ∀ pp (passes : Keyed.Once.Any.Passes pp), (Keyed.InBatches.Any.keyed passes.toPasses (providers pp passes.toPasses)).named.Secure (Keyed.InBatches.Any.forBatches pp)
      pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) ζ) :
    (Any.scheme providers placings planner).IsSecure (fun spec par => Keyed.Once.Any.Passes (planner.derive spec par)) 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) ζ := by
  have each pp (passes : Keyed.Once.Any.Passes pp) := moved (R := Keyed.InBatches.relation id pp.Valid pp.IsVerdict pp.Admitted) (R' := Arch.Any.relation Arch.Any.alone pp) (placing := placings pp passes.toPasses) (allows := fun ρ => (pp.publicFiles ρ).allows)
    (P := Any.roomKeys passes.toPasses (providers pp passes.toPasses)) (group := fun _ => ()) (Arch.Proof.faithful_of fun _ => ⟨_, Keyed.CommitKeys.index_run rfl, fun _ => rfl⟩) (fun _ _ _ _ => Arch.Proof.holds_iff) (Batched.byKey_secure (k pp passes)) (Keyed.InBatches.Late.blind (model := passes.keys.extractor) (safeguard := passes.keys.safeguardExtractor))
    (Keyed.InBatches.Any.places passes)
  refine byKeyInBatches_isSecure (fun _ _ => BatchedByKey.ifPasses_secure fun passes => ?_) (fun _ _ => BatchedByKey.ifPasses_onLinks fun passes => (each _ passes).2)
    fun _ _ passes => ⟨BatchedByKey.ifPasses_givesKeys (fun _ => (Moves.givesKeys _).2 (Keyed.CommitKeys.givesKeys fun _ => ⟨_, rfl⟩)) passes, ⟨⟨Keyed.Any.PublicParameters.base _⟩, fun _ => ⟨Keyed.Any.PublicParameters.base _, rfl⟩⟩, some, fun _ => passes.requests.1⟩
  simp only [Any.onBatches, dif_pos passes.toPasses, exists_prop_of_true passes.toPasses]; exact (each _ passes).1
end Proof
open Keyed.InBatches in
/-- **Batches for any keys.** -/
theorem isSecure_forAnyKeys (planner : Keyed.Any.Planner) (rule : Keyed.Any.Rule) (placings) :
    (Any.scheme (Any.byRule rule) placings planner).IsSecure (fun spec par => Keyed.Once.Any.Passes (planner.derive spec par)) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Proof.forAnyKeys planner fun pp passes => let own := rule pp passes.toPasses
    Any.secure passes (Keyed.AsRun.Any.Proof.opens · own) (Any.Proof.complete passes (Any.Proof.asks _)) (Any.Proof.hidden passes (Any.Proof.asks _)) Keyed.InBatches.Proof.back
open Keyed.InBatches in
/-- **With drawn tables and all draws from keys.** -/
theorem isSecure_forAnyKeys_fromKeys (planner : Keyed.Any.Planner) (runs placings) :
    (Any.scheme (Any.fromKeys runs) placings planner).IsSecure (fun spec par => Keyed.Once.Any.Passes (planner.derive spec par)) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 :=
  Proof.forAnyKeys planner fun pp passes => let run := runs pp passes.toPasses
    Any.secure passes (Any.Proof.openedFromKeys run.rules run.keys) (Any.Proof.completeFromKeys passes (Any.Proof.asks _) run.keys) (Any.Proof.hiddenFromKeys passes (Any.Proof.asks _) run.keys) Keyed.AsRun.Proof.back
/-- **One client**, as InBatches.oneClient. -/
theorem oneClient_forAnyKeys {α β ε ζ} (providers placings planner Admits) : let X := Any.scheme providers placings planner; X.IsSecure Admits α β ε ζ → ∃ spare, (X.alone spare).IsSecure Admits α β ε ζ := fun secure =>
  have k pp : (Any.named providers placings pp).batching.HasParts := BatchedByKey.ifPasses_hasParts fun _ => Proof.parts
    ⟨fun π => ⟨(π.1, ⟨π.2.names, π.2.safeguardNames, π.2.batch⟩), (π.2.client, π.2.evidence), rfl⟩, ⟨fun _ => ([], [])⟩⟩
  ⟨fun pp => (k pp).2.some, secure.alone _ fun pp => (k pp).1⟩
/-- **Keys and a client's check are those of KL/ArchRequestTop.** -/
theorem sameVerifier_forAnyKeys (pp : Keyed.Any.PublicParameters) (passes : pp.Passes) (provider placing) (rule : passes.Rule) (other) : Proof.Same (Any.keyed passes provider placing) (Arch.Any.keyed rule other) :=
  Proof.sameLate (modes := Keyed.Late.Any.modes passes.keys) (place := Keyed.Late.Any.place _) _
/-- **There are rules for the places**, without a draw, under which a setup takes each batch that some of its places admit, so each request that KL/ArchRequestTop takes alone. -/
theorem notEmpty_forAnyKeys : ∃ placings : Any.Placings, (∀ pp passes, (placings pp passes).draws = 0) ∧ ∀ (pp : Keyed.Any.PublicParameters) (_ : pp.Passes) ρ, let takes := (Any.onBatches placings).room pp ρ
    (∀ places l, pp.Admitted ⟨ρ, places⟩ (l.map fun x => Keyed.alone x.score x.below) → takes l) ∧ ∀ x, (Arch.Any.relation Arch.Any.alone pp).takes ρ x → takes [x] := by
  choose placings rule k using fun (pp : Keyed.Any.PublicParameters) (passes : pp.Passes) => placed (room := fun mode : pp.Mode => mode.1) (fun ρ => ⟨Arch.Any.home passes ρ, rfl⟩) pp.Admitted
  refine ⟨placings, rule, fun pp passes ρ => ⟨fun places l y => ⟨passes, k pp passes ⟨ρ, places⟩ l y⟩, ?_⟩⟩
  rintro x ⟨-, mode, rfl, y⟩; exact ⟨passes, k pp passes mode [x] y⟩
end KL.Arch.InBatches
