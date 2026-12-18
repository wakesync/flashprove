-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftInstall
import Proofs.Extra.LiftUnder
import Proofs.Published.Main

open scoped Proofs.Conditions

/-! Installations under published masters are simulated after given answers, from their public part, the master matrices and the public coins. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical

namespace KL.Final.HallBy
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Proofs.Joint (taggedTells hall_tells)
open scoped Proofs.Blind.Kernel
variable {G : FloorBy} {J : HallBy G} {O : J.Other} {standIn : J.Secrets} {x : (J.redo O).Secrets} {P : Fin J.m → Issue}
attribute [local irreducible] Given.Close Star.At.Below in
theorem under_close [Lifetime] (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn) (k : Tied x) (told : ∀ e, (J.joined e).told = (P (J.rootOf e)).tie.told)
    (told' : ∀ e, (O.tie e).joined.told = (P (J.rootOf e)).tie.told) (rows : ∀ j, x.rows j = (P j).rows) (t) {l : QueryLog} {q} (fewer : q + l.length ≤ Lifetime.turns * 2 ^ 50) :
    Given.Close (I := J.seated) l ((programUnder (J := J.mark t) (standIn.mark t) P).simulatorFrom (l.lookup ·)) (seatsUnder (J := (J.redo O).mark t) (x.mark t) P) (fun b => PMF.pure (taggedTells (J := J.redo O) x b))
      ⟨HallBy.takes (J := J.redo O) x, Lifetime.turns, q, 2 ^ 64⟩ (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * Given.stuckAt l) := by
  let _ : Star.At.Given := ⟨l⟩
  have near := under_at (J := J.mark t) (P := P) (O := O.mark _) (standIn := standIn.mark _) (x := x.mark t) (asked := q) fewer (room.mark _) quiet stands k told told' rows
  exact close_congr (congrArg (fun f b => PMF.pure (f b)) (hall_tells (x.mark t))) (same% (Proofs.Blind.close_of_below (l := l) near))
end KL.Final.HallBy

namespace Proofs.Published
open Statements Proofs.Prover Proofs.Sites Proofs.Joint Proofs.Own Proofs.Core.At Proofs.Core.Shared HashCore.F128
open KL.Final (Chair HallBy)
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared
variable {n : ℕ} {V : Installation n} {S : Statements.Searches}

/-- The services with these secrets and public coins are simulated after given answers. -/
def BackedWith (D : StandFor V.publicPart S) (y : V.Secrets) (coins : Fin V.ties.masters → PublishedRandomness) (N : ℕ) : Prop := ∀ (t : StepCount) c M (Q : Trace) q, q + Q.length ≤ 2 ^ 70 →
  D.Backs (V.serviceWith S y M coins c) (fun m => scoreOf c y m.1) (V.limits y 0).admits (V.leak y) (Q.lookup ·) t q (N * t / 2 ^ 156 + t / 2 ^ 160 + (5 : ℕ) * stuckAt (Q.lookup ·))

attribute [local irreducible] Stand.Backs VerifiableInference.Given.Close

theorem backs_under {c : Fin (V.coServices.last + 1)} {Z : Seating V c} (few : V.coServices.count + V.judges ≤ 16) {N L} {same : Z.leaves = L} {y : V.Secrets} {x : (Z.hall N same).Secrets} (holds : Z.Holds N same y x)
    {coins : Fin V.ties.masters → PublishedRandomness} {P : Fin V.ties.masters → KL.Final.Issue} (issues : ∀ j, Issues (V.ties.tie (V.ties.maker j)) (V.ties.labels (V.ties.maker j)) (y.masters.master j) (y.masters.masterArrays j) (coins j) (P j))
    (cells : N = V.cells) (none : S.count = 0) (M) {G g} {Q : Trace} {t q ε} (most : t ≤ 2 ^ 64)
    (close : ∀ v (l : Trace), l.length ≤ Q.length + 2 ^ 48 → VerifiableInference.Given.Close (I := (Z.hall N same).seated) l ((G v).simulatorFrom (l.lookup ·))
      (HallBy.seatsUnder (J := (Z.hall N same).mark (Z.marksOf ((Z.indexes S).tags v))) (x.mark _) P) (fun b => PMF.pure (taggedTells x b))
      ⟨HallBy.takes x, t, q + t * (5 * 2 ^ 47 + 4) + 2 ^ 58, 2 ^ 64⟩ (ε + 4 * VerifiableInference.Given.stuckAt l)) :
    (Z.stand few same G g).Backs (V.serviceWith S y M coins c) (fun m => scoreOf c y m.1) (V.limits y 0).admits (V.leak y) (Q.lookup ·) t q (ε + (5 : ℕ) * stuckAt (Q.lookup ·)) := by
  rw [show ((5 : ℕ) : ℝ≥0∞) = 4 + 1 by norm_num]
  exact Seating.backs few holds none (s := fun made => HallBy.seatsUnder (J := (Z.hall N same).mark (Z.marksOf ((Z.indexes S).tags made))) (x.mark _) P) most
    (fun h => under_starts (Z := Z.under _ _) (holds.mark _ _) issues cells none M (Z.marked_under (S := S) h)) close

theorem total_backed [V.Total] (consistent : V.Consistent) (fit : V.Fit .univ) (none : S.count = 0) {standIn : V.Secrets} (quiet : standIn.coServices.Quiet)
    (A : ∀ j, (V.ties.tie (V.ties.maker j)).sameWeights.reference.Secret) (σ : Fin V.ties.masters → Arrays Scalar) (coins : Fin V.ties.masters → PublishedRandomness) :
    ∃ D : Option (StandFor V.publicPart S), ∀ p (y : (redo V p).Secrets), y.masters.master = A → y.masters.masterArrays = σ →
      ∃ d ∈ D, BackedWith (V := redo V p) d y coins (∑ i, ((V.server i).bound.links + 1)) := by
  obtain ⟨Z, fill₀, guests⟩ := shared_seating V 0 consistent standIn
  obtain ⟨x₀, holds₀⟩ := Z.holds_exists V.cells rfl standIn fill₀
  have few : V.coServices.count + V.judges ≤ 16 := by simpa using fit.1
  by_cases some : ∀ j, ∃ u, Issues (V.ties.tie (V.ties.maker j)) (V.ties.labels (V.ties.maker j)) (A j) (σ j) (coins j) u
  · choose P issues using some
    let U : Z.Below (S := S) (N := V.cells) rfl := fun made => HallBy.programUnder (x₀.mark (Z.marksOf ((Z.indexes S).tags made))) P
    let g v : Opener () FlashProve.Compiler.openingAt FlashProve.Compiler.bitsInTurn (2 ^ 24) (U v) :=
      .ofLaid (FlashProve.Compiler.Bits.laying _ (HallBy.lives_few (x₀.mark _)) _) (FlashProve.Compiler.Bits.laying_starts _ _ _)
    refine ⟨.some (Z.stand few rfl U g), ?_⟩
    rintro p y rfl rfl
    refine ⟨_, rfl, fun t c M Q q short => ?_⟩
    let := Late.lifetime t
    obtain ⟨G, fill⟩ := guests p c consistent y
    obtain ⟨x, holds⟩ := G.seating.holds_exists V.cells (L := Z.leaves) rfl y fill
    have k v (l : Trace) (le : l.length ≤ Q.length + 2 ^ 48) := HallBy.under_close (P := P) (O := G.other V.cells rfl) (x := x) (Z.room _ rfl fit le_rfl) (holds₀.quiet quiet) holds₀.tied
      holds.tied (told_is Z issues) (told_is G.seating issues) (fun j => (holds.rows j).trans (issues j).rows.symm) (Z.marksOf ((Z.indexes S).tags v)) (fewerAt t.2.1 short le)
    rw [Seating.copies_eq] at k
    have z := backs_under (V := redo V p) (Z := G.seating) few holds issues rfl none M (G := byKernel% U) (g := byKernel% g) (Q := Q) (t := t) (q := q) (ε := (∑ i, ((V.server i).bound.links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 160)
      (t.2.2.trans (by norm_num)) (byKernel% k)
    exact byKernel% z
  · refine ⟨.none, ?_⟩
    rintro p y rfl rfl
    obtain ⟨G, fill⟩ := guests p 0 consistent y
    obtain ⟨x, holds⟩ := G.seating.holds_exists V.cells (L := Z.leaves) rfl y fill
    exact (some fun j => issue_exists (G.seating.grounded _) _ _ _ _ _ (G.seating.joined_eq _) (x.tied (V.ties.maker j))
      ((congrArg x.rows (V.ties.makes j)).trans (holds.rows j)) ((congrArg Prod.fst (congrFun holds.fill _)).trans (congrArg y.masters.masterArrays (V.ties.makes j)))).elim

/-- **Servers that all fit, under published masters, with no search.** Judges may share commitments. -/
theorem published_backed (none : S.count = 0) : ∃ D : ∀ K : PublicInstallation n, (∀ j, (K.ties.tie (K.ties.maker j)).sameWeights.reference.Secret) → (Fin K.ties.masters → Arrays Scalar) →
      (Fin K.ties.masters → PublishedRandomness) → Option (StandFor K S), ∀ V : Installation n, V.Consistent ∧ V.Fit .univ → V.publicPart.HasQuietSecrets → ∀ (y : V.Secrets) coins,
    ∃ d ∈ D V.publicPart y.masters.master y.masters.masterArrays coins, BackedWith d y coins (∑ i, ((V.server i).bound.links + 1)) := by
  refine (by_known Installation.publicPart (F := fun K : PublicInstallation n => (∀ j, (K.ties.tie (K.ties.maker j)).sameWeights.reference.Secret) → (Fin K.ties.masters → Arrays Scalar) →
      (Fin K.ties.masters → PublishedRandomness) → Option (StandFor K S)) (fun _ _ _ _ => .none) (fun V => V.Total ∧ (V.Consistent ∧ V.Fit .univ) ∧ ∃ y : V.Secrets, y.coServices.Quiet) (fun V => V.Total)
    (fun V D => ∀ (y : V.Secrets) coins, ∃ d ∈ D y.masters.master y.masters.masterArrays coins, BackedWith d y coins (∑ i, ((V.server i).bound.links + 1))) fun V ⟨_, ok, y, quiet⟩ => ?_).imp
    fun _ k V ok ⟨V', q, same, quiet⟩ y coins => ?_
  · choose D k using total_backed (S := S) ok.1 ok.2 none quiet
    refine ⟨D, fun V' same _ => ?_⟩
    obtain ⟨p, rfl⟩ := redo_of same
    refine ⟨D, HEq.rfl, fun y coins => ?_⟩
    rw [show ∑ i, (((redo V p).server i).bound.links + 1) = ∑ i, ((V.server i).bound.links + 1) from Finset.sum_congr rfl fun | .inl _, _ | .inr _, _ => rfl]
    exact k _ _ coins p y rfl rfl
  have ok' : (totalInstallation V').Consistent ∧ (totalInstallation V').Fit .univ := by
    obtain ⟨p, e⟩ := redo_of (V := totalInstallation V') (V₀ := totalInstallation V) same
    rw [e]; exact ok
  obtain ⟨d, m, k⟩ := k (totalInstallation V) ⟨totalInstallation V', same, inferInstance, ok', lift q, quiet⟩ inferInstance (lift y) coins
  refine ⟨d, m, fun t c M Q q few => ?_⟩
  rw [total_service y M coins c, installation_limits, installation_leak, score_total]
  exact k t c M Q q few
end Proofs.Published
