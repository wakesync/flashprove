-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.PublishedMasters
import Proofs.Published.Start

open scoped Proofs.Conditions

/-! Completeness and zero knowledge under published masters. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Proofs.Published
open Statements Proofs.Prover Proofs.Sites Proofs.Joint HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted Star.Node Kits.Master Kits.outset)
open KL.Final (Chair HallBy FloorBy JoinedBy Issue)
open VerifiableInference (RandomizedOracleAlgorithm)
open Proofs.Keys (Asks bound_bind bound_before bound_mono bound_pure keys_hides)
open scoped ENNReal Proofs.Blind.Kernel
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared

def underSlots {G : FloorBy} {J : HallBy G} {ι} (P at') (N : KL.Indexes p128 ι) (x : J.Secrets) : KL.Final.BySlot (HallBy.underAhead P at' N x) :=
  .ahead (I := J.seated) fun _ => ((FlashProve.Compiler.Bits.laying _ (HallBy.lives_few (x.mark _)) _).sealed (FlashProve.Compiler.Bits.laying_starts _ _ _)).kept

variable {n : ℕ} {V : Installation n} {S : Statements.Searches}

set_option smartUnfolding false
set_option maxHeartbeats 1000000 in
theorem hidden [V.Total] (consistent : V.Consistent) (fit : V.Fit .univ) (none : S.count = 0) (agree : V.publicPart.IndicesAgree S) {standIn : V.Secrets} (quiet : standIn.coServices.Quiet) (A : ∀ j, (V.ties.tie (V.ties.maker j)).sameWeights.reference.Secret) (σ : Fin V.ties.masters → Arrays Scalar) (coins : Fin V.ties.masters → PublishedRandomness) :
    ∃ sim : ServiceSimulator (V.interface S) (List (Option ℕ × ℕ)) (List ℕ), Bits.PageSlots sim ∧ ∀ p (y : (redo V p).Secrets), y.masters.master = A → y.masters.masterArrays = σ → ∀ M (t : StepCount) c,
      ZeroKnowledgeBy (I := (redo V p).interface S) sim ((redo V p).serviceWith S y M coins c) ((redo V p).leak y) ((redo V p).limits y t)
        ((∑ i, ((V.server i).bound.links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 157 + 1 / 2 ^ 143 + 1 / 2 ^ 250) := by
  obtain ⟨Z, fill₀, guests⟩ := shared_seating V 0 consistent standIn
  obtain ⟨x₀, holds₀⟩ := Z.holds_exists V.cells rfl standIn fill₀
  have few : V.coServices.count + V.judges ≤ 16 := by simpa using fit.1
  by_cases some : ∀ j, ∃ u, Issues (V.ties.tie (V.ties.maker j)) (V.ties.labels (V.ties.maker j)) (A j) (σ j) (coins j) u
  · choose P issues using some
    refine ⟨simulator (Z.turns id) (Z.seatsBehind S V.cells rfl) (Z.readSeats S V.cells rfl) (HallBy.underAhead P Z.marksOf (Z.indexes S) x₀),
      simulator_slots _ _ (Fine.behind (same := Z.seats_back S V.cells rfl) fun _ => Seating.seats_fine (Z := Z.under _ _) few) (underSlots ..), ?_⟩
    rintro p y rfl rfl M t c
    let := Late.lifetime t
    obtain ⟨G, fill⟩ := guests p c consistent y
    obtain ⟨x, holds⟩ := G.seating.holds_exists V.cells (L := Z.leaves) rfl y fill
    have fair := Z.fair agree few (none ▸ Nat.zero_le _)
    have k := HallBy.under_ahead (P := P) Z.marksOf (asked := 2 ^ 64 + t + t * (5 * 2 ^ 47 + 4) + 2 ^ 58) fair (fewer t.2.1) (O := G.other V.cells rfl) (x := x)
      (Z.room _ rfl fit le_rfl) (holds₀.quiet quiet) holds₀.tied (G.seating.room V.cells (L := Z.leaves) rfl fit (Nat.le_of_eq rfl)) holds.tied (told_is Z issues) (told_is G.seating issues)
      fun j => (holds.rows j).trans (issues j).rows.symm
    rw [Seating.copies_eq] at k
    have z := transfer holds issues rfl few none M (byKernel% fair) (t := t) (ε := (∑ i, ((V.server i).bound.links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 157 + 1 / 2 ^ 143) (sim := byKernel% (HallBy.underAhead P Z.marksOf (Z.indexes S) x₀)) (byKernel% k)
    exact byKernel% z
  · refine (Bits.blank_opens (I := V.interface S) (blankPublished V.publicPart S) .none .none (fun _ (_ : List Unit) => []) _ _).imp fun _ u => ⟨u.slots, ?_⟩
    rintro p y rfl rfl M t c
    obtain ⟨G, fill⟩ := guests p c consistent y
    obtain ⟨x, holds⟩ := G.seating.holds_exists V.cells (L := Z.leaves) rfl y fill
    exact (some fun j => issue_exists (G.seating.grounded _) _ _ _ _ _ (G.seating.joined_eq _) (x.tied (V.ties.maker j))
      ((congrArg x.rows (V.ties.makes j)).trans (holds.rows j)) ((congrArg Prod.fst (congrFun holds.fill _)).trans (congrArg y.masters.masterArrays (V.ties.makes j)))).elim

section
open Proofs.Own
set_option maxHeartbeats 1000000 in
theorem total_service (y : V.Secrets) (M) (coins : Fin V.ties.masters → PublishedRandomness) (c) : V.serviceWith S y M coins c = (totalInstallation V).serviceWith S (lift y) M coins c := by
  let q (state : Fin V.coServices.count → Kept) := V.ties.proveWith y.masters coins fun i => ((state i).2.releases.1, (state i).2.ρ false)
  have a := heq_of_eq (siteStarts_eq y c); have b := heq_of_eq (judgeStarts_eq y c)
  have k := built_congr (V := V) (S := S) (draw := inOrder fun _ => drawShared V.cells) (searches := S.prove M) (each_eq y c) a b (HEq.refl q)
  exact same% k
end

end Proofs.Published

open Proofs.Joint Proofs.Own Proofs.Bits Proofs.Published Statements
set_option smartUnfolding false
set_option maxHeartbeats 2000000

