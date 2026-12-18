-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftInstall

open scoped Proofs.Conditions

/-! Installations without searches are simulated after given answers, from their public part. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical

namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites Proofs.Own Proofs.Core.At Proofs.Core.Shared HashCore.F128
open KL.Final (Chair HallBy)
open FlashProve.Compiler.Joint (ownFace)
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts drawShared
variable {n : ℕ} {V : Installation n} {S : Statements.Searches}

attribute [local irreducible] Stand.Backs VerifiableInference.Given.Close in
theorem Seating.seats_backs {c} {Z : Seating V c} (few : V.coServices.count + V.judges ≤ 16) {N L} {same : Z.leaves = L} {y x} (holds : Z.Holds N same y x) (none : S.count = 0) (M) {G : Z.Below (S := S) (N := N) same} {g} {Q : Trace} {t q ε k} (most : t ≤ 2 ^ 64)
    (close : ∀ v (l : Trace), l.length ≤ Q.length + 2 ^ 48 → VerifiableInference.Given.Close l ((G v).simulatorFrom (l.lookup ·)) (HallBy.seatsAt x (Z.marksOf ((Z.indexes S).tags v))) (fun b => PMF.pure (taggedTells x b))
      ⟨HallBy.takes x, t, q + t * (5 * 2 ^ 47 + 4) + 2 ^ 58, 2 ^ 64⟩ (ε + k * VerifiableInference.Given.stuckAt l)) :
    (Z.stand few same G g).Backs (V.service S y c (inOrder fun _ => drawShared N) (S.prove M)) (fun m => scoreOf c y m.1) (V.limits y 0).admits (V.leak y) (Q.lookup ·) t q (ε + (k + 1) * stuckAt (Q.lookup ·)) :=
  Seating.backs few holds none most (fun h => Seating.seats_starts (Z := Z.under _ _) (holds.mark _ _) none M (Z.marked_under (S := S) h)) close

attribute [local irreducible] Stand.Backs VerifiableInference.Given.Close in
/-- **Servers that all fit, with ties and no search.** Judges may share commitments. -/
theorem ring_backed (none : S.count = 0) : ∃ D : ∀ K : PublicInstallation n, Option (StandFor K S), ∀ V : Installation n, V.Consistent ∧ V.Fit .univ → V.publicPart.HasQuietSecrets →
    ∃ d ∈ D V.publicPart, Backed V d (2 ^ 70) (fun t => (∑ i, ((V.server i).bound.links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 160) 5 := by
  refine backed_of (Ok := fun V => V.Consistent ∧ V.Fit .univ) (ε := fun K t => (∑ i, ((K.server i).bound.links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 160) (fun _ k => ⟨k.1, k.2⟩) (fun _ _ k => ⟨k.1, k.2⟩) fun V _ ok standIn quiet => ?_
  obtain ⟨Z, fill₀, guests⟩ := shared_seating V 0 ok.1 standIn
  obtain ⟨x₀, holds₀⟩ := Z.holds_exists V.cells rfl standIn fill₀
  have few : V.coServices.count + V.judges ≤ 16 := by simpa using ok.2.1
  let P : Z.Below (S := S) (N := V.cells) rfl := fun made => byKernel% (HallBy.seatsProgram (x₀.mark (Z.marksOf ((Z.indexes S).tags made))))
  let g v : Opener () FlashProve.Compiler.openingAt FlashProve.Compiler.bitsInTurn (2 ^ 24) (P v) :=
    byKernel% (Opener.ofLaid (HallBy.seatsLaid (x₀.mark (Z.marksOf ((Z.indexes S).tags v)))) (FlashProve.Compiler.Bits.joint_start ..))
  refine ⟨Z.stand few rfl P g, fun p t c y M Q q short => ?_⟩
  let := Late.lifetime t
  obtain ⟨G, fill⟩ := guests p c ok.1 y
  obtain ⟨x, holds⟩ := G.seating.holds_exists V.cells (L := Z.leaves) rfl y fill
  have k v (l : Trace) (le : l.length ≤ Q.length + 2 ^ 48) := HallBy.seats_close (O := G.other V.cells rfl) (x := x) (Z.room _ rfl ok.2 le_rfl) (holds₀.quiet quiet) holds₀.tied
    (G.seating.room V.cells (L := Z.leaves) rfl ok.2 (Nat.le_of_eq rfl)) holds.tied (Z.marksOf ((Z.indexes S).tags v)) (fewerAt t.2.1 short le)
  rw [Seating.copies_eq] at k
  have z := Seating.seats_backs (V := redo V p) few holds none M (G := byKernel% P) (g := byKernel% g) (Q := Q) (t := t) (q := q) (k := 4) (ε := (∑ i, ((V.server i).bound.links + 1) : ℕ) * t / 2 ^ 156 + t / 2 ^ 160)
    (t.2.2.trans (by norm_num)) (byKernel% k)
  rw [show (4 + 1 : ℝ≥0∞) = (5 : ℕ) by norm_num] at z
  exact byKernel% z
end Proofs.Joint
