-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootRun.lean: the prover of KL/KeyedGRunKits under a pinned root: drawn tables, fillers, a freshly drawn slot, links by kit. Definitions. -/
import KL.KeyedRootByKit
import KL.KeyedGRunKits
import KL.KeyedOnceRootMix
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing
namespace Kits.Root
variable {K : Kits} (R : K.Root)
/-- Providers to draw from. All pick the same weights for the rows. -/
structure Several (X : Type) (count : ℕ) where
  kits : Fin (count + 1) → X → K.Provider
  weights : R.Rows → K.Model
  names : ∀ i x, K.Model → (kits i x).Randomness → K.Kit → DeterministicOracleAlgorithm Bytes
  files : ∀ i x, R.Rows → (kits i x).Randomness → RandomizedOracleAlgorithm (R.Coins × R.Files)
abbrev slotFace : Interface := (K.wholeFace.also R.Files).asking (Option ℕ)
abbrev BySlot := ServiceSimulator R.slotFace (Option (List Bool × List ℕ)) (Option (List ℕ))
variable {R} {X Drawn : Type} {count : ℕ} (D : R.Several X count)
def Several.one (i : Fin (count + 1)) : R.Providers X := ⟨D.kits i, D.weights, D.names i, D.files i⟩
/-- It draws one, and deals as Kits.Provider.dealing. Root and twins are those of the one drawn. -/
def Several.dealing (seating : Seating K.Place) (company : K.Model → K.Safeguards → K.Place → ClientRequest → ℕ → List ClientRequest) : R.Providers X :=
  ⟨fun x => .dealing (D.kits · x) seating company, D.weights, fun x model r => D.names r.1 x model r.2, fun x rows r => D.files r.1 x rows r.2⟩
def BySlot.without (inner : R.BySlot) : K.BySlot := { inner with start := fun count => (inner.start count).map fun (c, published, state) => (c, published.1, state) }
/-- **The simulator** is Kits.seatedByKit, on a service that also shows root and twins at its start. -/
def seatedByKit (provider : R.Provider) {Key : Type} (key : Key → K.Place × ℕ) (inner : R.BySlot) (seating : Seating K.Place) (count : ℕ) : (byKit provider key).Simulator Unit := let S := Kits.seatedByKit provider.kits key inner.without seating count
  { State := S.State
    start := (inner.start count).map fun (_, published, state) => let one kit := (published.1 kit).2.headD CodeToy.Argument.noFiles
      let model kit := cut (headLength (K.modes kit).model) ((published.1 kit).1, (one kit).weights); let safeguard kit := cut (headLength (K.part kit)) ((one kit).safeguardCommitment, (one kit).safeguardWeights)
      let root := R.laid published.2 fun kit => (one kit).names
      some (((((), ()), fun name => (key name, key name)), ((root.1, (model · |>.1)), root.2, (model · |>.2)), (noRoot, (safeguard · |>.1)), noTwins, (safeguard · |>.2)), state, [], 0)
    answer := S.answer
    prove := S.prove
    renew := S.renew }
/-- What the proofs take from a line-up: Kits.slotService, which also shows root and twins at its start. -/
def slotService (first : DeterministicOracleAlgorithm X) (budget : K.Kit → LinkBudget) (draw : RandomizedOracleAlgorithm Drawn)
    (outset : ∀ i x model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((D.kits i x).service model safeguards kit).within (budget kit)).State))
    (more : ∀ i x rows safeguards, ((D.kits i x).whole budget draw (outset i x) (D.weights rows) safeguards).State → RandomizedOracleAlgorithm R.Files) (rows : R.Rows) (safeguards : K.Safeguards) : Service R.slotFace :=
  drawnService fun i => (((D.one i).behind first).whole budget (drawBehind first draw) (outsetBehind first (D.kits i) budget (outset i)) (moreBehind first (D.one i) budget draw (outset i) (more i)) rows safeguards).asking () slotPart
end Kits.Root
open KL.Klv KL.Final
/-- **The service's simulator**, as Ring.onceInner; it opens each slot at its ask. -/
def Ring.slotsInner {J : Final.Ring} (standIn : J.circle.Secrets) : ServiceSimulator (J.taggedFace.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  unshown (X := J.Made) (J.indexes.simulator (I := J.taggedFace.asking (Option ℕ)) Function.curry fun t =>
    Compiler.Joint.slotsSimulator ((Final.Ring.fleetAt t).sites standIn.own) ((Final.Ring.fleetAt t).firsts standIn.own) (Final.Ring.ownFiles t standIn))
namespace Tree
variable (T : Tree)
/-- **What the provider runs**: rules for the kits to draw from, a dealer, and as in Rule the weights and the twins' hands for the rows. -/
structure Run (seating : Seating (Beside.kits T.beside).Place) where
  kits : Beside.Run T.beside seating
  weights : T.Model → T.beside.Weights
  hand : ∀ rows e, let staff := (T.site (T.ties.memberOf e)).provider.toStaff; (T.ring.circle.tie e).bound.Hand (staff.tables, (weights rows).1 _, staff.tables.blank)
  rows : ∀ rows e, (hand rows e).rows = rows.1.1
variable {T} {seating : Seating (Beside.kits T.beside).Place} (run : T.Run seating)
def Run.rule (i : Fin (run.kits.count + 1)) : T.Rule := ⟨run.kits.rules i, run.weights, run.hand, run.rows⟩
def Run.several : T.rooted.Several T.ring.Made run.kits.count := ⟨fun i => (run.rule i).providers.kits, run.weights, fun i => (run.rule i).providers.names, fun i => (run.rule i).providers.files⟩
def Run.providers : T.rooted.Providers T.ring.Made := run.several.dealing (seating.on (Beside.untagged T.beside)) fun w s m => run.kits.dealer.batch w s (Beside.untagged T.beside m)
/-- **The argument**, with links by kit, extractor and simulator. -/
def Run.pinned [Lifetime] {Key : Type} (key : Key → (Beside.seals T.beside).Place × ℕ) (standIn : T.ring.circle.Secrets) : NamedByKey 256 Key T.Model (Beside.Safeguards T.beside) Request Unit (Fin (T.last + 1)) :=
  Kits.Root.pinnedByKit (R := T.rooted) (Y := Beside.outers T.beside) T.under.twinOnce run.providers key (Beside.index T.beside (Beside.roomOf key)) T.extractor (Beside.someSafeguards T.beside)
    (Kits.Root.seatedByKit _ _ (Ring.slotsInner standIn) (seating.on (Beside.untagged T.beside)) Lifetime.turns)
end Tree
end KL.Keyed
