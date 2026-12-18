-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Handed
import Proofs.Blind.Kernel
import Proofs.Blind.Rings

/-! Sites with ties, simulated from other hands, as a court takes them. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.ambiguousOpen false
set_option linter.auxLemma false
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace KL
open HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Proofs.Blind
open scoped Proofs.Blind.Kernel
open FlashProve.Compiler.Joint (ownFace First)
attribute [local irreducible] FlashProve.Compiler.withSalts

abbrev partSites {Tail : Type} (S : Kits.Sites ℕ Tail) (parts : ∀ i, PartsAt (S.node i)) (x : ∀ i, (S.node i).Secrets)
    (admits : ∀ i, (S.node i).T.Mode → List ClientRequest → Prop) : Kits.Sites ℕ Tail :=
  { S with node i := ((parts i).node (S.node i).budget).narrow (· = x i) (admits i) }

open Compiler.Joint in
theorem staged_of [Lifetime] {Tail : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites ℕ Tail) (parts : ∀ i, PartsAt (S.node i)) (x admits) (hands : ∀ i, Handed (S.node i) (parts i) fun _ => True) {y} (L : (partSites S parts x admits).Lives x y) {bounds}
    (good : S.Good bounds ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ (2 ^ 26) (2 ^ 48) (2 ^ 53))
    {m k : ℕ} {nodeOf : Fin k → Fin S.m} {stockOf : Fin k → Fin m} {maker : Fin m → Fin k} {a₀ a : ∀ e, Rig (S.node (nodeOf e)).T.Randomness} (kin : ∀ e, (a₀ e).Kin (a e))
    (roots : Compiler.Joint.Good (Rig.star S.node nodeOf stockOf maker a₀) (First S.toKits) (fun j => (a₀ (maker j)).D.plans.opens * (a₀ (maker j)).D.plans.serves)
      (1 / 2 ^ 180) (1 / 2 ^ 381) ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 25) (2 ^ 53 + 2 ^ 48))
    (sided : Sided (S := partSites S parts x admits) L.first y x) (sided₀ : Sided (S := S) L.first S.blank fun i => (S.node i).honest.blank)
    (ready : (Rig.star (partSites S parts x admits).node nodeOf stockOf maker a).Ready (Rig.hands (partSites S parts x admits).node nodeOf stockOf maker a x) (1 / 2 ^ 180))
    (ready₀ : (Rig.star S.node nodeOf stockOf maker a₀).Ready (Rig.hands S.node nodeOf stockOf maker a₀ fun i => (S.node i).honest.blank) (1 / 2 ^ 180))
    {shows : Fin S.m → ℕ} (shown : ∀ e, shows (nodeOf e) ≠ 0)
    (first : ∀ e g, S.number e = 0 → (S.node (S.site e)).shape g = ((S.life e).part g).copy.2 ∧
      ∀ τ, ((Rig.star S.node nodeOf stockOf maker a₀).atNode τ (S.site e) g).flatten.toFinset.card ≤ shows (S.site e) * (bounds e).opens)
    (few : S.m ≤ 16 ∧ S.n ≤ 2 ^ 16 ∧ m ≤ 32 ∧ k ≤ 32) (small : ∀ e, (bounds e).abort ≤ 1 / 2 ^ 180 ∧ (bounds e).guess ≤ 1 / 2 ^ 381 ∧ (S.life e).batches ≤ 2 ^ 15)
    (valid : ∀ e, (S.life e).bare.Valid (y e)) (tied : S.Tied y) (matched : S.Matched y)
    (room : ∀ e, (S.life e).batches + (if S.number e = 0 then shows (S.site e) else 0) ≤ (bounds e).serves) (rare : ∑ e, (if S.number e = 0 then shows (S.site e) else 0) ≤ 2 ^ 10) :
    let A := partSites S parts x admits
    let files := Rig.files A.node nodeOf stockOf maker a x; let files₀ := Rig.files S.node nodeOf stockOf maker a₀ fun i => (S.node i).honest.blank
    (∀ i, ∃ b o, Nonempty ((A.node i).Good b ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩ o (2 ^ 53 + 2 ^ 48))) →
    (∀ r, (files r).QueryBound (2 ^ 60) ∧ (files₀ r).QueryBound (2 ^ 60)) →
    Proofs.Blind.Staged (Mode := (Star.nodes S.node).Mode) (Compiler.Joint.service A files x) (Compiler.Joint.program S L.first files₀)
      (leakOfAll fun i => (A.node i).tells (x i)) (fun m => (A.node m.1).takes m.2) S.n := by
  choose h V blank e _ using hands
  obtain rfl := funext e
  intro A files files₀ each cheap
  have nodes i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((A.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) :=
    let ⟨_, _, k⟩ := each i; ⟨(· = x i), admits i, _, ⟨2 * 2 ^ 24 + 1, 2 ^ 26 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 51⟩, _, le_rfl, k⟩
  refine ⟨⟨meet (S := A) (x := x) good nodes cheap L.first (by clear * - few; simp only [Kits.turn, A] at few ⊢; omega) _⟩,
    ⟨fun σ _ _ => Ride.qb_mono _ ((turn_asks (S := A) (x := x) (more := files) (sizes := ⟨0, 0, 0, _, 0, 0⟩) nodes σ).1 _ _) (by norm_num),
      fun σ _ _ _ => Ride.qb_mono _ (((program_asks (S := S) (fun r => (cheap r).2) good L.first).2 σ).1 _ _ _) (by norm_num [Kits.turn])⟩, fun q le => ?_⟩
  have := ring_two S h x blank admits L good kin roots sided sided₀ ready ready₀ shown first (b := Lifetime.turns) (q := q) (p := 2 ^ 64)
    fun lists more inner places cheap => Compiler.Joint.above_hides good few.2.1 small valid tied matched room rare inner places cheap
      (c := if q ≤ Lifetime.turns * 2 ^ 50 then 71 else 252) (by clear * - few le; split <;> omega) _
  refine fun run E => (this run E).trans (add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_right
    (Compiler.Joint.bondError_le (n := S.n) few.2.2.1 few.2.2.2 few.2.1 (Nat.mul_le_mul_left _ (by norm_num)) (by norm_num [Kits.turn]) le) 2)).trans ?_))
  have sum {n a b : ℝ≥0∞} (u : a + 2 * (Lifetime.turns / 2 ^ 159) ≤ Lifetime.turns / b) (v : (1 / 2 ^ 249 + 2 * (Lifetime.turns / 2 ^ 160) : ℝ≥0∞) ≤ Lifetime.turns / 2 ^ 157) : n * a + 1 / 2 ^ 249 + 2 * (n * Lifetime.turns / 2 ^ 159 + Lifetime.turns / 2 ^ 160) ≤ n * Lifetime.turns / b + Lifetime.turns / 2 ^ 157 :=
    le_of_eq_of_le (by rw [mul_div_assoc n]; ring) (add_le_add ((mul_le_mul_right u n).trans_eq (mul_div_assoc ..).symm) v)
  clear * - sum
  refine sum ?_ ?_ <;> (try split_ifs) <;> over_turns

end KL
