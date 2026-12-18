-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Halls
import Proofs.Blind.Reseat
import Proofs.Joint.Hall

open scoped Proofs.Conditions

/-! Installations with the same public part have the same hall, with other tables. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open KL.Final (Chair HallBy HallsBy FloorBy JoinedBy)
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts

variable {n : ℕ} {V : Installation n} {c : Fin (V.coServices.last + 1)} (Z : Seating V c)

/-- The installation with another rest, on the same seats. -/
structure Seating.Guest (p : Private V.publicPart) (c' : Fin (p.last + 1)) where
  consistent : (redo V p).Consistent
  tables : ∀ k, (Z.seat k).Tables
  at' : ∀ i, Seated (redo V p) c' i (Z.seat (place V i)) (tables _)
  same : ∀ i, (at' i).μ = (Z.at' i).μ
  fill : Fin V.ties.count → Masters.Fill

variable (V c) in
theorem shared_seating [V.Total] (consistent : V.Consistent) (some : V.Secrets) :
    ∃ Z : Seating V c, Z.fill = Masters.fillOf some.masters ∧
      ∀ p c', (redo V p).Consistent → ∀ y : (redo V p).Secrets, ∃ G : Z.Guest p c', G.fill = Masters.fillOf y.masters := by
  choose s T k using fun i => shared_seat V c i some
  choose i g owns using consistent.2.2.1
  have each (i) : ∃ k₀ : Seated V c i (s ((place V).symm (place V i))) (T _), k₀.Shared := by rw [Equiv.symm_apply_apply]; exact k i
  choose k₀ shared using each
  refine ⟨⟨consistent, fun k => s ((place V).symm k), fun _ => T _, k₀, fun k => (i k, g k), owns, _, fun _ _ => KL.Indexes.nothing, fun _ _ => KL.Indexes.nothing⟩, rfl, fun p c' ok y => ?_⟩
  choose T' k' using fun i => shared i p c' y
  let U := Equiv.piCongrLeft (fun k => (s ((place V).symm k)).Tables) (place V) T'
  have each (i) : ∃ k : Seated (redo V p) c' i (s ((place V).symm (place V i))) (U (place V i)), k.μ = (k₀ i).μ := by
    rw [show U (place V i) = T' i from Equiv.piCongrLeft_apply_apply ..]; exact k' i
  choose k same using each
  exact ⟨⟨ok, U, k, same, _⟩, rfl⟩

namespace Seating.Guest
variable {Z} {p : Private V.publicPart} {c' : Fin (p.last + 1)} (G : Z.Guest p c')

abbrev seating : Seating (redo V p) c' := ⟨G.consistent, Z.seat, G.tables, fun i => (G.at' i).reading _ (G.same i), Z.owner, Z.owns, G.fill, Z.marks, Z.made⟩

set_option maxHeartbeats 2000000 in
theorem kin (e) : (G.seating.tie e).joined.root = (Z.tie e).joined.root ∧ (G.seating.tie e).joined.plans = (Z.tie e).joined.plans ∧
    (G.seating.tie e).joined.request = (Z.tie e).joined.request ∧ (G.seating.tie e).joined.labels = (Z.tie e).joined.labels := by
  rw [G.seating.joined_eq, Z.joined_eq]; exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
abbrev other (N : ℕ) {L} (same : Z.leaves = L) : (Z.hall N same).Other := ⟨G.tables, G.seating.tie, (G.seating.hall N same).same, G.kin⟩

end Seating.Guest
end Proofs.Joint
