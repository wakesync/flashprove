-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WheelOnce.lean: bounds for setups beside common roots, at the queries under all keys. The proofs are theirs. -/
import KL.GlueWheel
import KL.AheadShy
import KL.JointIds
noncomputable section
namespace KL
section
open FlashProve FlashProve.Compiler VerifiableInference Finset
open scoped ENNReal Classical
set_option maxHeartbeats 2000000 in
/-- The error of a star, where indexers and openings ask too. -/
theorem starErrorOnce [Lifetime] {S : Compiler.Star ℕ} {opens spare : Fin S.n → ℕ} {z : Fin S.n → ProverSizes} (n : S.n ≤ 16) (m : S.m ≤ 32) (k : S.k ≤ 32) (links : ∀ i, (S.node i).budget.links ≤ 2 ^ 15)
    (sizes : ∀ i, (z i).states ≤ 2 ^ 26 + 2 ∧ (z i).oracles ≤ 2 ^ 24 ∧ (z i).slots ≤ 2 ^ 24 ∧ (z i).start ≤ 2 ^ 48 ∧ (z i).batch ≤ 2 ^ 51) : let a := 2 ^ 53 + 2 ^ 48
    S.error (2 ^ 25) (fun i => ⟨opens i, (S.node i).budget.batches + 1, spare i, 1 / 2 ^ 180, 1 / 2 ^ 381⟩) z (1 / 2 ^ 180) (1 / 2 ^ 381) ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, a, 0⟩ a Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 16 * (2 ^ 48 + 2 ^ 49) + 2 ^ 48) + (1 / 2 ^ 143 + 1 / 2 ^ 250) ≤ Lifetime.square / 2 ^ 168 := by
  have none {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
    rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
    rintro choice ⟨copy, many⟩
    exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
  have most : (univ.sup fun j => (z j).slots) ≤ 2 ^ 24 := Finset.sup_le fun j _ => (sizes j).2.2.1
  have sum {f : Fin S.n → ℝ≥0∞} {b c : ℝ≥0∞} (u : ∀ i, f i ≤ 30 * Lifetime.square / 2 ^ 177) (v : b ≤ Lifetime.turns / 2 ^ 155) (y : 16 * (30 * Lifetime.square / 2 ^ 177) + Lifetime.turns / 2 ^ 155 + (1 / 2 ^ 143 + 1 / 2 ^ 250) ≤ c) : ∑ i, f i + b + (1 / 2 ^ 143 + 1 / 2 ^ 250) ≤ c :=
    le_trans (add_le_add_left (add_le_add ((sum_le_card_nsmul _ _ _ fun i _ => u i).trans (by rw [card_fin, nsmul_eq_mul]; gcongr; exact_mod_cast n)) v) _) y
  have four {a b c d e : ℝ≥0∞} (s : a ≤ Lifetime.turns / 2 ^ 158) (t : b ≤ Lifetime.turns / 2 ^ 158) (u : c ≤ Lifetime.turns / 2 ^ 158) (v : d ≤ Lifetime.turns / 2 ^ 158) (y : Lifetime.turns / 2 ^ 158 + Lifetime.turns / 2 ^ 158 + Lifetime.turns / 2 ^ 158 + Lifetime.turns / 2 ^ 158 ≤ e) : a + b + c + d ≤ e := le_trans (by gcongr) y
  refine sum (fun i => ?_) (le_trans (mul_le_mul_right (four (e := Lifetime.turns / 2 ^ 156) ?_ ?_ ?_ ?_ ?_) 2) ?_) ?_
  all_goals
  try simp only [Star.Node.more, Star.rootError, Star.swapError, Star.total, hidingErrorWithLinks, Compiler.hidingError, none (min_le_right _ _), none le_rfl, mul_zero, add_zero, zero_add]
  try grw [links i, most, (sizes i).1, (sizes i).2.1, (sizes i).2.2.1, (sizes i).2.2.2.1, (sizes i).2.2.2.2]
  try grw [k]
  try grw [n, m]
  over_turns
end
namespace Final.Wheel
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
variable {J : Wheel} {X : Fin J.n → Type} {P : ∀ i, Star.Parts (J.Mode i) (X i) (J.Drawn i × Salts) ℕ}
set_option maxHeartbeats 800000 in
/-- As hides, at more queries. -/
theorem hidesOnce [Lifetime] (makes : ∀ j, J.rootOf (J.maker j) = j) (same : ∀ e, (J.bound e).told = (J.bound (J.maker (J.rootOf e))).told) (many : J.n ≤ 16 ∧ J.k ≤ 32) {places : Fin J.n → ℕ}
    (wide : ∀ i g, ∑ e with J.nodeOf e = i ∧ J.guard e = g, (J.bound e).places ≤ places i) (roots : ∀ j, let t := J.bound (J.maker j); ∑ e with J.rootOf e = j, (J.bound e).places ≤ t.places * t.plansOf.serves)
    (shape : ∀ i, ((P i).node (J.budget i)).shape = (J.setup i).copyShape) (apart : ∀ e i d, ¬ ((P i).node (J.budget i)).Begins (chainInput Ride.zeros "batch" ((J.bound e).root.papers.describe ++ d)))
    {x x₀ z z₀} (fit : J.Fit P x z) (fit₀ : J.Fit P x₀ z₀) {V fits : ∀ _, _} {sizes : Fin J.n → ProverSizes} {opens spare : Fin J.n → ℕ}
    (node : ∀ i, Nonempty (((((P i).node (J.budget i)).blanked (x₀ i)).narrow (V i) (fits i)).Good ⟨places i, (J.budget i).batches + 1, spare i, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ (sizes i) (opens i) (2 ^ 53 + 2 ^ 48)) ∧ V i (x i) ∧ (J.budget i).links ≤ 2 ^ 15 ∧
      (sizes i).states ≤ 2 ^ 26 + 2 ∧ (sizes i).oracles ≤ 2 ^ 24 ∧ (sizes i).slots ≤ 2 ^ 24 ∧ (sizes i).start ≤ 2 ^ 48 ∧ (sizes i).batch ≤ 2 ^ 51)
    (shaped : ∀ i, Joint.Shaped ((((P i).node (J.budget i)).blanked (x₀ i)).narrow (V i) (fits i))) : let D e := (J.bound e).wide; let s := J.service P D z₀ x z
    (Ahead.Timid s ∧ s.start.QueryBound (2 ^ 61) ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound (2 ^ 55)) ∧ ∀ i y, (s.part σ i y).QueryBound 0) ∧ (J.service P D z₀ x z).AsksAtMost (2 ^ 61) (2 ^ 53 + 2 ^ 48) 0 ∧ ZeroKnowledgeBy ((J.program P D z₀ x₀ z₀).simulator.extend (Star.same _).remembering) (J.service P D z₀ x z) (leakOfAll fun i => ((P i).node (J.budget i)).leak (x i))
      (.all (fun i move requests => move.elim (requests = []) (fits i · requests)) Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 16 * (2 ^ 48 + 2 ^ 49) + 2 ^ 48) (2 ^ 64)) (Lifetime.square / 2 ^ 168 - (1 / 2 ^ 143 + 1 / 2 ^ 250)) := by
  intro D
  let S := ((J.star P D z₀).blanked (J.hands P D z₀ x₀ z₀)).narrow V fits; let at' x z : S.Secrets := { J.hands P D z₀ x z with }; let y := at' x z
  let any e : _ × J.Drawn (J.nodeOf e) := (z₀ e, fun _ _ => 0, fun _ _ => 0)
  have few e τ c : ((S.bond e).lists τ c).flatten.toFinset.card ≤ (J.bound e).places := le_of_le_of_eq (Ridden.few_lists (J.bound e).each (any e) τ c) (J.bound e).facts.2.2.2.2.2.1
  have m : J.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective makes)).trans (Fintype.card_fin _).le)).trans many.2
  have far (e y) (b : (S.bond e).Begins y) : (∀ i, ¬ (S.node i).Begins y) ∧ ∀ j, ¬ Star.Begins (S.stock j).part y := by
    obtain ⟨d, rfl⟩ : ∃ d, y = chainInput Ride.zeros "batch" ((J.bound e).root.papers.describe ++ d) := (J.bound e).facts.2.2.2.2.1 ▸ b
    refine ⟨fun i => apart e i d, fun j ⟨_, b⟩ => ?_⟩
    let f := (D (J.maker j)).front
    have no {l u v} (m : l ∈ ["weights", "safeguard", "sample", "sample2"]) (e : chainInput Ride.zeros "batch" u = chainInput Ride.zeros l v) : False := by
      obtain rfl := (clash e (by simp) (List.mem_append_left ["batch"] m)).1; simp at m
    exact b.elim (no (l := bif f then "weights" else "safeguard") (by cases f <;> simp)) (no (l := bif f then "sample" else "sample2") (by cases f <;> simp) ·.2)
  let good : S.Good _ _ _ _ _ _ _ _ _ := ⟨fun i => (node i).1.some, fun j => Ridden.stockGood (J.bound (J.maker j)).each _, fun e => Ridden.bondGood (J.bound e).each (any e) (J.bound e).facts.2.1 (J.bound e).facts.2.2.1,
    fun e c => (Bound.shapes _ _ (same e) (z₀ _) (any e) c).trans (congrArg (Star.Bond.order _ _ · c) (shape _).symm), fun τ => ⟨fun i c => (card_lists _ _ _ fun e => few e _ c).trans
      (le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun e _ => and_congr_right' (Eq.congr_left (J.bound e).facts.1)) fun _ _ => rfl) (wide i c)),
      fun j => (card_lists _ _ _ fun e => few e _ _).trans ((roots j).trans_eq (J.bound _).facts.2.2.2.2.2.2.symm)⟩, far⟩
  have ready {x z} (fit : J.Fit P x z) : S.Ready (at' x z) (1 / 2 ^ 180) := fun e h r drawn b made => by
    obtain ⟨w, k⟩ := (fit e).2 h r drawn (J.guard e)
    have made := Ridden.made (J.bound (J.maker (J.rootOf e))).each _ _ h b made
    exact Ridden.ready (w := w) (J.bound e).each (any e) _ _ _ _ (Bound.carried _ _ (same e) _ _ (fit e).1 _ made) (by rw [(J.bound e).facts.1]; exact k)
  have files r : (S.files y r).QueryBound (J.n * (2 ^ 53 + 2 ^ 48) + (J.m * (2 ^ 53 + 2 ^ 48 + 2) + J.k * (0 + (2 * (2 ^ 53 + 2 ^ 48) + 7)))) :=
    ManyProofsKit.qb_bind (Star.qb_each fun i => FewAlg.queryBound ((good.node i).turn.2 _ _).1.2) fun _ => ManyProofsKit.qb_bind (Star.qb_each fun _ => (Star.pre_bound (z := y) good).2 _ _) fun _ => qb_done (Star.qb_each fun e =>
      ManyProofsKit.qb_bind (Star.own_quiet _) fun _ => FewAlg.queryBound (Ridden.few_made (J.bound e).each ((J.bound e).facts.2.2.2.1.trans (Nat.le_add_right ..)) (any e) _ _ _ _)) _
  have most : J.n * (2 ^ 53 + 2 ^ 48) + (J.n * (2 ^ 53 + 2 ^ 48) + (J.m * (2 ^ 53 + 2 ^ 48 + 2) + J.k * (0 + (2 * (2 ^ 53 + 2 ^ 48) + 7)))) ≤ 2 ^ 61 := by omega
  have e : J.service P D z₀ x z = S.service y := rfl
  dsimp only; rw [e, program, ← Star.narrow_program ((J.star P D z₀).blanked (J.hands P D z₀ x₀ z₀)) V fits]
  have asks : (S.service y).AsksAtMost (2 ^ 61) (2 ^ 53 + 2 ^ 48) 0 := asks_more (asks_also (a := J.n * (2 ^ 53 + 2 ^ 48)) ⟨fun _ => True, qb_done (Star.qb_each fun i => (Star.Node.service_asks (good.node i) _).1) _, always_true _, fun σ _ =>
    ⟨fun _ _ => ⟨qb_done (((Star.Node.service_asks (good.node _) _).2 _).1 _ _) _, always_true _⟩, fun _ _ => ⟨((Star.tame_real (z := y) good).few _).2 _ _, always_true _⟩⟩⟩ fun σ => files _) most le_rfl
  exact ⟨⟨(Ahead.Timid.all fun i => .node (shaped i) _).also fun h ok u σ => u.roots shaped (fun j => (Ridden.formed (J.bound (J.maker j)).each).1 _) (fun e => (Ridden.formed (J.bound e).each).2 (any e)) _ _, asks.choose_spec.1,
      fun σ => ⟨fun _ _ => Ride.qb_mono _ (qb_done (((Star.Node.service_asks (good.node _) _).2 _).1 _ _) _) (by norm_num), fun _ _ => ((Star.tame_real (z := y) good).few _).2 _ _⟩⟩, asks,
    fun run => (Star.hides good ⟨fun i => (node i).2.1, ready fit⟩ (ready fit₀) rfl _ _ _ run).imp_left (·.trans (ENNReal.le_sub_of_add_le_right (by finiteness) (starErrorOnce many.1 m many.2 (fun i => (node i).2.2.1) fun i => (node i).2.2.2)))⟩
end Final.Wheel
end KL
