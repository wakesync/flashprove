-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Keyed
import Proofs.Framing.After

/-! The first steps: the indexers of the commit proofs, alone or after an algorithm of the page. -/

set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind.Sharp
open KL KL.Final KL.Paths FlashProve FlashProve.Compiler VerifiableInference Proofs.Prover Proofs.Under

def noStamps : Stamps := fun _ => ⟨someTag, [], default, default⟩

section
variable {S X : Type} (make : S → DeterministicOracleAlgorithm Stamps) (stamped : S → Stamps → S) (more : S → Stamps → Proofs.Keyed.More)

def plainStep (b : S) : Step S := ⟨Stamps, (make b).asExperimentStep, ((make b).underRule endRule).asExperimentStep, stamped b, more b, noStamps⟩
def afterStep (first : Statements.RandomizedAlgorithm X) (of : X → S) (one : X) : Step S :=
  ⟨X × Stamps, first.toSrc.bind fun x => (make (of x)).asExperimentStep.bind fun m => .done (x, m),
    first.toSrc.bind fun x => ((make (of x)).underRule endRule).asExperimentStep.bind fun m => .done (x, m), fun y => stamped (of y.1) y.2, fun y => more (of y.1) y.2, (one, noStamps)⟩

theorem plain_law (b h) : (plainStep make stamped more b).ruled.run h = PMF.pure ((make b).evaluate (Statements.ruledHash h)) :=
  (Statements.Src.run_step ..).trans (congrArg _ (Statements.Src.evaluate_endRuled ..))

theorem after_law (first : Statements.RandomizedAlgorithm X) (of one h) : (afterStep make stamped more first of one).ruled.run h =
    (first.run h).map fun x => (x, (make (of x)).evaluate (Statements.ruledHash h)) := by
  erw [run_bind', Statements.RandomizedAlgorithm.run_toSrc]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  erw [run_bind', Statements.Src.run_step, PMF.pure_bind, Statements.Src.evaluate_endRuled]; rfl

variable {make stamped more} (few : ∀ b, (make b).asExperimentStep.QueryBound (2 ^ 42)) (cheap : ∀ b m c l, (more b m c l).asExperimentStep.QueryBound (2 ^ 49))
include few cheap
theorem plain_short (b) : (plainStep make stamped more b).Short 0 := 
  ⟨⟨bound_mono _ (by norm_num) (few b), fun h e => (plain_law ..).trans (.trans (congrArg (fun h => PMF.pure ((make b).evaluate h)) e) (Statements.Src.run_step ..).symm)⟩, cheap b⟩
theorem after_short {first : Statements.RandomizedAlgorithm X} {n} (short : first.QueryBound n) (of one) : (afterStep make stamped more first of one).Short n :=
  ⟨⟨ManyProofsKit.qb_bind ((first.queryBound_toSrc n).2 short) fun x => bound_mono _ (show 2 ^ 42 + 0 ≤ _ by norm_num) (ManyProofsKit.qb_bind (few _) fun _ => trivial), fun h e => by
    rw [after_law, show Statements.ruledHash h = h from e]
    erw [run_bind', Statements.RandomizedAlgorithm.run_toSrc]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    erw [run_bind', Statements.Src.run_step, PMF.pure_bind]; rfl⟩, fun _ => cheap _ _⟩
end

theorem pasting_cheap {Mode W G V : Type} {modes : Modes (Mode × Tag) W G V} {Y : Outer modes} {has made n}
    (k : ∀ cs x, ((Y.stamp made).paste cs x).asExperimentStep.QueryBound n) (c l) : (Proofs.Keyed.pasting Y has made c l).asExperimentStep.QueryBound n :=
  Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (k ..)

section
variable (setup : Setup) {X : Type}
abbrev oneStep := plainStep (fun b => (setup.outerUnder b).make) setup.stamped (oneMore setup)
abbrev oneAfter := afterStep (X := X) (fun b => (setup.outerUnder b).make) setup.stamped (oneMore setup)
variable {setup} (formed : setup.FormedOnce)
include formed
theorem one_short (b) : (oneStep setup b).Short 0 :=
  plain_short (fun b => (PublicFiles.cheapUnder b formed setup.accepted).1) (fun b _ => pasting_cheap ((PublicFiles.cheapUnder b formed setup.accepted).2 _)) b
theorem oneAfter_short {first : Statements.RandomizedAlgorithm X} {n} (short : first.QueryBound n) (of one) : (oneAfter setup first of one).Short n :=
  after_short (fun b => (PublicFiles.cheapUnder b formed setup.accepted).1) (fun b _ => pasting_cheap ((PublicFiles.cheapUnder b formed setup.accepted).2 _)) short of one
end

variable {kinds : ℕ → Bool} (rooms : Rooms kinds) {X : Type}
abbrev roomsStep := plainStep (fun b => (rooms.outerUnder b).make) rooms.stamped (roomsMore rooms)
abbrev roomsAfter := afterStep (X := X) (fun b => (rooms.outerUnder b).make) rooms.stamped (roomsMore rooms)
variable {rooms} (formed : rooms.FormedOnce)
include formed
theorem rooms_short (b) : (roomsStep rooms b).Short 0 :=
  plain_short (fun b => (Rooms.cheapUnder formed b).1) (fun b _ => pasting_cheap ((Rooms.cheapUnder formed b).2 _)) b
theorem roomsAfter_short {first : Statements.RandomizedAlgorithm X} {n} (short : first.QueryBound n) (of one) : (roomsAfter rooms first of one).Short n :=
  after_short (fun b => (Rooms.cheapUnder formed b).1) (fun b _ => pasting_cheap ((Rooms.cheapUnder formed b).2 _)) short of one

end Proofs.Blind.Sharp
