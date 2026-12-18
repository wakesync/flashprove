-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAnyKeysKeyedServe.lean: statements 4 and 5 for any number of setups on one pair of commitments, under seals. No index is made ahead: a batch names key, places and tag, and its key is indexed then. -/
import KL.PathsSchemeKeys
import KL.FinalKeyedRooms
noncomputable section
namespace KL.Paths.Sealing
open FlashProve FlashProve.Compiler VerifiableInference
variable {Mode Tag W S V M : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (named : M ≃ Mode × Tag) (R : Type)
/-- As recast, but a batch names its tag, and its program is indexed then. -/
def lately : Recast (proofsOnly M (List ProofFiles) R) M (List ProofFiles) (sealedProofs Mode Tag R).BatchFile where
  Known := Commitment × ProofFiles
  start c p := pure (c, p.headD CodeToy.Argument.noFiles)
  shows p _ := p
  mode _ := id
  back := id
  back_mode _ _ := rfl
  file k m f := do
    let own ← X.make (named m).1
    pure ((((named m).2, own.sealed), ← X.pasted ⟨_, pure own, fun made _ => made⟩ own k.1 k.2 (named m).1 f.1, f.2), id)
  part f x := (f.2.1, x.2)
abbrev madeAt (h : Hash) : Indexing Mode Tag := ⟨Unit, pure (), fun _ m => (X.make m).evaluate h⟩
variable {X named R}
theorem lately_asks {a b} (x : ∀ m, (X.make m).asExperimentStep.QueryBound a) (y : ∀ made cs m files links, (X.paste made cs m files links).asExperimentStep.QueryBound b) : (X.lately named R).Asks 0 (a + b) :=
  ⟨fun _ _ => trivial, fun _ _ _ => Ride.qb_bind (q := b) (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (y ..))) _ _ (x _)⟩
end KL.Paths.Sealing
namespace KL.Final.Keys
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {Name : Type} (keys : Keys Name)
abbrev Asked : Type := Σ key, (keys.setup key).Places × Tag
def named : keys.Asked ≃ keys.Places × Tag := ⟨fun m => (⟨m.1, m.2.1⟩, m.2.2), fun m => ⟨m.1.1, m.1.2, m.2⟩, fun _ => rfl, fun _ => rfl⟩
abbrev askedTurns : Interface := (keyedBatches keys.Asked).withLinks (List ProofFiles)
variable {keys}
/-- The view without the tags in the modes. -/
def untagged (view : ServiceView keys.askedTurns) : ServiceView (keyedTurns keys.Places) := { view with batches := view.batches.map fun y => (y.1.map fun m => (keys.named m).1, y.2) }
namespace Staff
variable (staff : keys.Staff) (budget : LinkBudget)
def askedLimits [Lifetime] : Limits (Option keys.Asked) := Limits.withLinks ⟨fun m => staff.Admitted (keys.named m).1, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
variable (safeguard : keys.Safeguard) (weights : keys.Weights) (hash : Hash)
/-- The leak is that without seals. -/
def askedLeak (batch : VerifiableInference.Batch (Option keys.Asked)) := (staff.asAsked.leak safeguard weights ⟨batch.mode.map fun m => (keys.named m).1, batch.members⟩).map fun told => (told.1.2, told.2)
end Staff
namespace Keyed.Serve
open Keys.Proof Keys.Keyed.Proof
variable (formed : keys.Formed) {staff : keys.Staff} {s : keys.Safeguard} {w : keys.Weights} (routine : Routine staff s w) {budget} (renews : staff.Renews budget)
theorem admitted [Lifetime] : ∀ m l, staff.askedLimits.admits m l → (Limits.withLinks ⟨fun m => (adopting routine).troupe.Fits (w, s) (keys.named m).1, 0, 0, 0⟩).admits m (l.map ((Cards.Rooms.scores staff.tagged staff.firstClass w).tag m))
  | none, _, y => List.map_eq_nil_iff.2 y
  | some ⟨i, z, t⟩, l, y => by
    have e : (Cards.Rooms.scores staff.tagged staff.firstClass w).tag (some ⟨i, z, t⟩) = fun r => withClass ((staff.score w i r).getD 0) r := tag_eq staff w i z
    exact (congrArg (fun f => (adopting routine).troupe.Fits (w, s) ⟨i, z⟩ (l.map f)) e).mpr (Keys.Proof.fits (adopting routine) w s ⟨i, z⟩ l y)
end Keyed.Serve
end KL.Final.Keys
