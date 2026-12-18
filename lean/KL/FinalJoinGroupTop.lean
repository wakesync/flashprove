-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinGroupTop.lean: statements 4 and 5 for branches under roots. Limits: branches, roots and the numbers of the tied copies are fixed ahead, all tags show at the start, no safeguard has a root or is shared between branches. So it doesn't cover a site that is linked later on a new master. After KL/FinalJoinRootsTop. -/
import KL.FinalJoinGroupHides
import KL.FinalJoinGroupServes
import KL.FinalJoinRootsTop
noncomputable section
namespace KL.Final.Branching
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable (G : Branching)
/-- Each branch meets the queries of the others too. -/
def error [Lifetime] (serves : Fin G.n → ℕ) (most : ℕ) : ℝ≥0∞ := ∑ j, 3 * (G.branch j).error (serves j) / 2 + ((G.n * most + 2) * Lifetime.turns : ℕ) / 2 ^ 158 + 1 / 2 ^ 142
variable {G}
abbrev Tables (G : Branching) : Type := ∀ j, (G.branch j).Tables
/-- The service that first draws all tables, those of roots and twins too. With keys all draws are hashed, by one schedule in one unbroken state: sites that run apart aren't covered. -/
def drawn {x : G.Secrets} {count} (tables : Fin (count + 1) → G.Tables) (hands : Fin (count + 1) → G.Hands x) (keys : Option (KeyPlan G.interface.Call)) : Service G.interface :=
  Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (G := G.runBy fun j => (G.branch j).taking (tables c j)) (x := x) ⟨(hands c).hand, (hands c).own, (hands c).rows⟩
variable (formed : G.Formed) {opens batches shows most} (room : G.HasRoom opens batches shows most) {standIn : G.Secrets} (quiet : ∀ j, (G.branch j).Quiet (standIn j)) (stands : G.Hands standIn)
include formed room quiet
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
/-- **Statements 4 and 5 for several provers whose sites join on the way, under secret roots**, under all keys, for all providers on the same plans, fixed or drawn, by one simulator with its own tables, weights and rows. -/
theorem serves [Lifetime] {others : G.Others} {x : (G.runBy others).Secrets} :
    let Serves service error := HoldsInEveryRun (I := G.interface) service G.limits ((G.runBy others).Served x) ∧ ZeroKnowledgeBy (simulator stands) service (leak (G := G.runBy others) x) G.limits error
    (∀ hands : (G.runBy others).Hands x, Serves (service (G := G.runBy others) hands) (G.error batches most)) ∧ ∀ count (tables : Fin (count + 1) → (G.runBy others).Tables) (hands : Fin (count + 1) → (G.runBy others).Hands x) keys,
      Serves (drawn (G := G.runBy others) tables hands keys) (G.error batches most + if keys.isSome then Lifetime.square / 2 ^ 190 else 0) := by
  have small : ∑ j, 3 * Compiler.Yard.error ((G.branch j).firsts none + (G.branch j).links none) (G.branch j).copies (batches j) / 2 + ((G.n * most + 2) * Lifetime.turns : ℕ) / 2 ^ 158 + 1 / 2 ^ 143 + 1 / 2 ^ 250 ≤ G.error batches most := by
    rw [error, add_assoc]; refine add_le_add (add_le_add (Finset.sum_le_sum fun j _ => ENNReal.div_le_div_right (mul_le_mul_right le_self_add _) _) le_rfl) ?_; in_reals; norm_num
  refine ⟨fun hands => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Proof.found (G := G.runBy others) hands formed) (fun _ _ _ => id) run h view seen h rfl, ((Proof.hides formed room quiet stands hands).underRule endRule_rare).mono' small⟩, fun n tables hands keys => ?_⟩
  let K := G.runBy others; let by' c : G.Others := fun j i => ⟨((K.branch j).taking (tables c j) i).1, rfl, rfl⟩
  let own c : (G.runBy (by' c)).Hands x := ⟨(hands c).hand, (hands c).own, (hands c).rows⟩
  have same c : leak (G := G.runBy (by' c)) x = leak (G := K) x := funext fun b => congrArg (PMF.map _) (congrFun (Joining.Proof.taken (tables c b.mode.1) (x _)).1 _)
  have served c : Served (G := G.runBy (by' c)) x = Served (G := K) x := by
    have a j : Joining.joined (J := (G.runBy (by' c)).branch j) = Joining.joined (J := K.branch j) := funext fun l => congrArg (List.filterMap · l) (funext fun | (.inr _, .inr (some _), _) | (.inr _, .inr none, _) | (.inr _, .inl _, _) | (.inl _, _, _) => rfl)
    have b j : Joining.Served (J := (G.runBy (by' c)).branch j) (x j) = Joining.Served (J := K.branch j) (x j) := (Joining.Proof.taken (tables c j) (x j)).2
    funext h v; simp only [Served, joined, a, b]; rfl
  exact ⟨keyed_holds (I := G.interface) keys (fun _ _ _ => id) fun c => served c ▸ Proof.found (G := G.runBy (by' c)) (own c) formed,
    undrawn (keyed_hides (I := G.interface) keys (fun c => ⟨Proof.asks (R := G.runBy (by' c)) formed ⟨room.few.1, room.few.2.1⟩ (own c), same c ▸ Proof.hides formed room quiet stands (own c)⟩) small (Joining.Roots.price (a := 2 ^ 64 + (2 ^ 46 + 2 ^ 59)) (by omega) (by omega)))⟩
end KL.Final.Branching
