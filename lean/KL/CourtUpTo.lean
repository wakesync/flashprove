-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CourtUpTo.lean: KL/JointCourt at more queries, and files written anew beside further files. -/
import KL.JointCourt
import KL.RecastAll
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.Recast
open FlashProve.Compiler
variable {I : Interface} {M P F X Y : Type} (R : Recast I M P F)
/-- First files in another form. -/
def showing (read : X → I.Published) (write : P → Y) : Recast { I with Published := X } M Y F := { R with start c p := R.start c (read p), shows p k := write (R.shows (read p) k) }
theorem view_showing {read : X → I.Published} {write : P → Y} {f : I.Published → X} (back : ∀ p, read (f p) = p) (h) (u : ServiceView I) :
    (R.showing read write).view h (Joint.posted f u) = Joint.posted (I := I.as M P F) write (R.view h u) := by
  simp only [view, showing, Joint.posted, back]; rfl
end VerifiableInference.Recast
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Counted Star Kits
variable {n k : ℕ} {Mode Note Files Report : Type} {K : Fin k → Stock} {P : Program (ownFace Mode Files Report) (Option (List Bool × List ℕ)) (Option (List Report))} {node : Fin n → Node Report}
set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
theorem court_upTo [Lifetime] {asked : ℕ} (fewer : asked ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) {s : Service (ownFace Mode Files Report)} {told admits ε p} (meet : Meet s P (2 ^ 69) (2 ^ 26) (4 * 2 ^ 24 * Lifetime.turns) Lifetime.turns) (turns : (∀ σ m r, (s.batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ σ m r a, (P.batch σ m r a).QueryBound (3 * 2 ^ 53))
    (near : ∀ q ≤ Lifetime.turns * 2 ^ 56, Below s.world (P.world told) ⟨admits, Lifetime.turns, q, p⟩ ε) {x : ∀ j, (node j).Secrets} (valid : ∀ j, (node j).honest.Valid (x j)) (few : n ≤ 16 ∧ k ≤ 16)
    (good : ∀ j, ∃ a b z o, Nonempty ((node j).Good ⟨a, (node j).budget.batches, b, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ z o (2 ^ 54)) ∧ (node j).budget.links ≤ 2 ^ 15 ∧ z.states ≤ 2 ^ 26 + 2 ∧ z.oracles ≤ 2 ^ 24 ∧ z.slots ≤ 2 ^ 24 ∧ z.start ≤ 2 ^ 48 ∧ z.batch ≤ 2 ^ 51)
    (stock : ∀ j, Nonempty ((K j).Good 0 0 ⟨2 * 2 ^ 20 + 1, 4 * 2 ^ 20 + 2, 2 ^ 20, 1, 2 ^ 48, 0⟩)) (y) : let S := court Note K (member Note s fun j => (node j).service (x j)) y
    Below S.world ((courtProgram Note K P node).world (leakOfAll fun i => (who i).told told (none, none) fun j => (node j).tells (x j))) (Limits.all (fun i => (who i).admits admits fun j => (node j).takes) Lifetime.turns asked p) (ε + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) ∧
    S.AsksAtMost (2 ^ 74) (3 * 2 ^ 53) 0 ∧ (courtProgram Note K P node).Asks (2 ^ 74) (3 * 2 ^ 53) := by
  choose a b z o good links sizes using good
  let t := member Note s fun j => (node j).service (x j); let Y := memberProgram Note P node; let q := asked + k * (2 ^ 48 + 2); let Q := q + ((n + 2) * 2 ^ 69 + Lifetime.turns * (3 * 2 ^ 53))
  let N : Who n → ℕ | .first => 4 * 2 ^ 24 * Lifetime.turns | .board => 0 | .other j => 4 * (z j).slots * Lifetime.turns
  let e : Who n → ℝ≥0∞ | .first => ε | .board => 0 | .other j => hidingErrorWithLinks ⟨a j, (node j).budget.batches, b j, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ (z j) 1 (node j).budget Lifetime.turns Q + (4 * (z j).slots * Lifetime.turns * Q : ℕ) * (1 / 2 ^ 256)
  have one j := Node.meet (good j).some (x j) (rate := 2 ^ 26) (by have := (sizes j).2.2.1; omega) Lifetime.turns
  have meets : ∀ w, Meet (t w) (Y w) (2 ^ 69) (2 ^ 26) (N w) Lifetime.turns := fun
    | .first => meetShowing _ meet le_rfl | .board => meetShowing _ boardMeet (Nat.zero_le _) | .other j => meetShowing _ (one j) (by norm_num)
  have steps : ∀ w, (∀ σ m r, ((t w).batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ σ m r a, ((Y w).batch σ m r a).QueryBound (3 * 2 ^ 53) := fun
    | .first => turns | .board => ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
    | .other j => ⟨fun σ _ _ => qb_mono _ (((one j).real.2 σ).1 _ _) (by norm_num), fun σ _ _ _ => qb_mono _ (((one j).made.2 σ).1 _ _ _) (by norm_num)⟩
  have least := Lifetime.least
  have most : Q ≤ Lifetime.turns * (27 * 2 ^ 50) := by simp only [Q, q]; omega
  have nears : ∀ w, Below (t w).world ((Y w).world (w.told told (none, none) fun j => (node j).tells (x j))) ⟨w.admits admits fun j => (node j).takes, Lifetime.turns, Q, p⟩ (e w) := fun
    | .first => below_showing _ (near Q (most.trans (Nat.mul_le_mul_left _ (by norm_num)))) | .board => below_showing _ board_below | .other j => below_showing _ (Near.below (Node.near (good j).some (valid j) _ _ _))
  have all := all_below (q := q) _ (fun i => meets (who i)) (fun i => steps (who i)) fun i => (nears (who i)).near
  have real : (Service.all fun i => t (who i)).start.QueryBound ((n + 2) * 2 ^ 69) ∧ ∀ σ, (∀ m r, ((Service.all fun i => t (who i)).batch σ m r).QueryBound (3 * 2 ^ 53)) ∧ ∀ u v, ((Service.all fun i => t (who i)).part σ u v).QueryBound 0 :=
    ⟨qb_done (qb_each fun _ => (meets _).real.1) _, fun σ => ⟨fun _ _ => qb_done ((steps _).1 ..) _, fun u _ => by simp only [Service.all]; cases σ.2[u]?; exacts [trivial, qb_done (((meets _).real.2 _).2 ..) _]⟩⟩
  have files := posts_bound fun j => (stock j).some
  have start : (n + 2) * 2 ^ 69 + k * (2 ^ 48 + 2) ≤ 2 ^ 74 := by omega
  refine ⟨fun run E => ?_, ⟨fun _ => True, qb_mono _ (ManyProofsKit.qb_bind real.1 fun _ => qb_done (files _) _) start, KL.always_true _, fun σ _ => ⟨fun _ _ => ⟨(real.2 σ).1 _ _, KL.always_true _⟩, fun _ _ => ⟨(real.2 σ).2 _ _, KL.always_true _⟩⟩⟩,
    qb_mono _ (ManyProofsKit.qb_bind (qb_done (qb_each fun _ => (meets _).made.1) _) fun _ => qb_done (files _) _) start, fun σ => ⟨fun _ _ _ => qb_done ((steps _).2 ..) _, fun u _ _ => ?_⟩⟩; swap
  · simp only [courtProgram, Program.also, Program.all]; cases σ.2[u]?; exacts [trivial, qb_done (((meets _).made.2 _).2 ..) _]
  rw [courtProgram, adding_program]
  refine (posts_below (fun j => (stock j).some) (c := plainly (Service.all fun i => t (who i))) y all (fun _ _ _ => rfl) (fun h w m => ?_) (Q := Lifetime.turns * 2 ^ 57) (real.imp_right fun u σ => (u σ).imp_left fun v _ => qb_done (v _ _) _) (show (n + 2) * 2 ^ 69 + (asked + Lifetime.turns * (3 * 2 ^ 53)) + k * (2 ^ 48 + 2) ≤ _ by clear * - few least fewer; omega) run E).trans (add_le_add le_rfl ?_)
  · obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨w, v, rfl⟩ := mem_map_run u
    exact funext fun _ => List.findSome?_eq_none_iff.2 fun i _ => congrFun ((meets _).start h _ (mem_each v i)).1 _
  have none {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have last {u v w r : ℝ≥0∞} (a : w ≤ n * (Lifetime.square / 2 ^ 172)) (b : r ≤ Lifetime.turns / 2 ^ 168) (c : u + v + Lifetime.turns / 2 ^ 168 ≤ Lifetime.turns / 2 ^ 167) : ε + u + (0 + v + w) + r ≤ ε + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167) :=
    le_of_eq_of_le (by ring) (add_le_add_right (add_le_add (a.trans_eq (mul_div_assoc ..).symm) ((add_le_add_right b _).trans c)) ε)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine last ((Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (by rw [Finset.card_fin, nsmul_eq_mul])) (searchError_le few.2 le_rfl) ?_
  all_goals
  simp only [who, Fin.cases_succ, Fin.cases_zero, e, N, hidingErrorWithLinks, Compiler.hidingError, none (min_le_right _ _), mul_zero, add_zero, zero_add]
  try grw [links j, most, (sizes j).1, (sizes j).2.1, (sizes j).2.2.1, (sizes j).2.2.2.1, (sizes j).2.2.2.2]
  over_turns
end FlashProve.Compiler.Joint
