-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointRing.lean: services on common masters, with roots and bonds, hide in one view. -/
import KL.JointTame
import KL.JointLay
import KL.JointSites
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Counted Star Kits
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} {T : Star Report} {nodeOf : Fin T.k → Fin S.m}
theorem ring_below {z z' : (onSites S T nodeOf).Secrets} {y} (L : S.Lives z.x y) {bounds sizes moves once asks} (good : S.Good bounds sizes moves once asks) {room abort guess once' M asks'}
    (roots : Good (onSites S T nodeOf) (First S.toKits) room abort guess once' M asks') (k : Sided L.first y z.x) (k' : Sided L.first S.blank z'.x) (r : (onSites S T nodeOf).Ready z abort) (r' : (onSites S T nodeOf).Ready z' abort)
    {shows : Fin S.m → ℕ} (some : ∀ e, shows (nodeOf e) ≠ 0) (first : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2 ∧ ∀ τ, ((onSites S T nodeOf).atNode τ (S.site e) g).flatten.toFinset.card ≤ shows (S.site e) * (bounds e).opens) {b q p ε}
    (near : let shows e := if S.number e = 0 then shows (S.site e) else 0; ∀ lists (more : _ → RandomizedOracleAlgorithm ((onSites S T nodeOf).Files × Entries)), (∀ e g, ∀ place ∈ (lists e g).flatten, place < ((S.life e).part g).copy.2.leaves) → (∀ e g, (lists e g).flatten.toFinset.card ≤ shows e * (bounds e).opens) →
      (∀ s, (more s).QueryBound (T.m * (once'.start + 2) + T.k * (asks' + (M * 2 ^ 41 + 5)))) → Below (above (real y) y shows lists more) (above (feigned y) S.blank shows lists more) (Limits.all (fun e => (S.life e).node.takes) b q p) ε) :
    Below (service S ((onSites S T nodeOf).files z) z.x).world ((program S L.first ((onSites S T nodeOf).files z')).world (leakOfAll fun i => (S.node i).tells (z.x i))) (Limits.all (fun i => (S.node i).takes) b q p)
      (ε + 2 * bondError (onSites S T nodeOf) M abort guess once' asks' (S.n * (9 * once + 18)) (turn sizes once asks) b q) := by
  have zero i := L.counts i 0 (Nat.zero_le _)
  have := ((same_start _ (served_eq (φ := real y) k) _).trans (bonds_below roots (tame_real good) (tame_feigned good y) (ready k r) (ready k' r') (limits := Limits.all (fun e => (S.life e).node.takes) b q p) fun L => by
    rw [last_eq zero some, last_eq zero some]
    refine near _ _ (fun e g => ?_) (fun e g => ?_) fun _ => more_bound roots .. <;> simp only [listsAt] <;> split
    exacts [(first e g ‹_›).1 ▸ lists_inside roots _ _ _, nofun, (first e g ‹_›).2 _, Nat.zero_le _])).trans (same_start _ (fun h => (served_eq (φ := feigned y) k' h).symm) _)
  rw [zero_add, add_zero] at this
  exact sites_below L this
end FlashProve.Compiler.Joint
