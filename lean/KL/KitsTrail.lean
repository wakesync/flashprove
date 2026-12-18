-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsTrail.lean: a prover along fixed coins that ends in a given result, behind the openings of two given trees. -/
import KL.KitsAsks
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
variable {α β : Type} (τ : Tosses) (a b : ℕ) (y : β)
/-- Star.along, with this result. -/
def trail : Strategy ℕ α → ℕ → Strategy ℕ (β × Bool)
  | .done _, _ => .done (y, true)
  | .message _ next, k => trail next k
  | .oracle name shape leaves next, k => .oracle name shape leaves (trail next k)
  | .coins count next, k => trail (next (values τ k count)) (k + 1)
  | .draw cells next, k => trail (next (values τ k cells.length)) (k + 1)
  | .answer names places _ next, k => .answer (names.filter fun n => n ≠ a ∧ n ≠ b) places false (trail next k)
  | .work _ next, k => trail (next true) k
theorem look {V : Type} (l : List (ℕ × V)) (u v : V) (names : List ℕ) : ((names.filter fun n => n ≠ a ∧ n ≠ b).filterMap ((l ++ [(a, u), (b, v)]).lookup ·)) = (names.filter fun n => n ≠ a ∧ n ≠ b).filterMap ((l ++ [(a, u)]).lookup ·) :=
  List.filterMap_congr fun n m => by have := of_decide_eq_true (List.mem_filter.1 m).2; simp [List.lookup_append, List.lookup_cons, beq_false_of_ne this.1, beq_false_of_ne this.2]
theorem trail_form (s : Strategy ℕ α) : ∀ k, let g := trail τ a b y s k; let g' := along τ a b s k; g.dropped = 0 ∧ (∀ shapes, s.Sends shapes → g.Sends shapes) ∧ (s.EvenLeaves → g.EvenLeaves) ∧
    (∀ τ' C D moves sent, let p := g'.play τ' [(a, C)] moves sent; g.play τ' [(a, C), (b, D)] moves sent = ⟨p.moves, (y, true), p.sent⟩) ∧
    (∀ h σ t trees T T' file, ((g.salted σ).run t (trees ++ [(a, T), (b, T')]) file).evaluate h = ((((g'.salted σ).run t (trees ++ [(a, T)]) file).evaluate h).1, y, true)) ∧
    (∀ q t trees trees' file file', Few (g'.run t trees file) q Any → Few (g.run t trees' file') q Any) ∧
    ∀ own A B C D taken, s.Regular (own ++ [(a, A), (b, B)]) taken → g.Regular (own ++ [(a, C), (b, D)]) 0 := by
  have coins (k c) : Coins c (values τ k c) := ⟨by simp [values], List.forall_mem_map.2 fun _ _ => length_digestBytes _⟩
  induction s with
  | done => exact fun _ => ⟨if_pos rfl, fun _ => id, id, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => done trivial, fun _ _ _ _ _ _ => id⟩
  | message _ _ ih => exact fun k => have ⟨p, q, r, s, t, u, v⟩ := ih k; ⟨p, q, r, s, t, u, fun _ _ _ _ _ _ => v _ _ _ _ _ _⟩
  | work _ _ ih => exact fun k => have ⟨p, q, r, s, t, u, v⟩ := ih true k; ⟨p, fun _ x => q _ (x _), fun x => r (x _), s, t, u, fun _ _ _ _ _ _ x => v _ _ _ _ _ _ x.2⟩
  | coins _ _ ih => exact fun k => have ⟨p, q, r, s, t, u, v⟩ := ih _ (k + 1); ⟨p, fun _ x => q _ (x _), fun x => r (x _), s, t, u, fun _ _ _ _ _ _ x => v _ _ _ _ _ _ (x.2 _ (coins ..))⟩
  | draw _ _ ih => exact fun k => have ⟨p, q, r, s, t, u, v⟩ := ih _ (k + 1); ⟨p, fun _ x => q _ (x _), fun x => r (x _), s, t, u, fun _ _ _ _ _ _ x => v _ _ _ _ _ _ (x.2.2 _ (coins ..))⟩
  | oracle n shape _ _ ih =>
    intro k; have ⟨p, q, r, s, t, u, v⟩ := ih k
    refine ⟨p, fun _ x => ⟨x.1, q _ x.2⟩, fun x => ⟨x.1, r x.2⟩, fun _ _ _ _ _ => s .., fun _ _ _ trees _ _ _ => ?_, fun _ _ _ _ _ _ => few_other (fun _ _ => few_other (fun _ _ => u _ _ _ _ _ _) _ _) _ _,
      fun own _ _ _ _ _ x => ⟨by simpa [List.lookup_append, List.lookup_eq_none_iff] using x.1, x.2.1, v ((n, shape) :: own) _ _ _ _ _ x.2.2⟩⟩
    simp only [trail, along, Strategy.salted, Strategy.run, evaluate_bind]; exact t _ _ _ (_ :: trees) ..
  | answer names _ _ _ ih =>
    intro k; have ⟨p, q, r, s, t, u, v⟩ := ih k
    refine ⟨p, q, r, fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ _ => ?_, fun _ _ _ _ _ _ => few_other (fun _ _ => u _ _ _ _ _ _) _ _, fun own _ _ _ _ _ x => ⟨fun n m => ?_, v _ _ _ _ _ _ x.2⟩⟩
    · simp only [trail, along, Strategy.play, look]; exact s ..
    · simp only [trail, along, Strategy.salted, Strategy.run, evaluate_bind, look]; exact t ..
    have := of_decide_eq_true (List.mem_filter.1 m).2
    simpa [List.lookup_append, List.lookup_cons, beq_false_of_ne this.1, beq_false_of_ne this.2] using x.1 n (List.mem_filter.1 m).1
/-- Both given trees are opened first. -/
def opening (next : Strategy ℕ α) : Strategy ℕ α := .answer [a] [0] false (.answer [b] [0] false next)
/-- What the moves show but for the given trees. -/
def retold (moves : List (Move ℕ)) : List (Move ℕ) := [.message (spelt ((), skeleton a b moves [])), .answer [] [] false []] ++ moves.flatMap (ownMove a b)
theorem retold_le (l : List (Move ℕ)) : (retold a b l).length ≤ l.length + 2 := by
  refine Nat.add_le_add_right (?_ : (l.flatMap (ownMove a b)).length ≤ _) 2
  induction l with
  | nil => rfl
  | cons y _ ih => cases y <;> simp only [List.flatMap_cons, ownMove, List.length_append, List.length_cons, List.length_nil] <;> omega
variable {s : Strategy ℕ (α × Bool)} {A B : TreeShape × Leaves} {shapes moves once} (neat : Neat s none [(a, A.1), (b, B.1)] shapes moves once)
include neat in
theorem told_form : let p := s.play τ [(a, A), (b, B)] [] []; let g := telling (spelt ((), skeleton a b p.moves [])) (trail τ a b y s 0)
    g.dropped = 0 ∧ g.Sends shapes ∧ g.EvenLeaves ∧ (∀ C D, g.Regular [(a, C), (b, D)] 0) ∧ (∀ t trees file, Few (g.run t trees file) (once + 1) Any) ∧
    (∀ τ' C D l, g.play τ' [(a, C), (b, D)] l [] = ⟨l ++ retold a b p.moves, (y, true), p.sent⟩) ∧ ∀ h (σ : ℕ × ℕ → Bytes) t T T' file, (∀ i, (σ i).length = 32) →
      ((g.salted σ).run t [(a, T), (b, T')] file).evaluate h = (file ++ code ((), (steps τ a b (s.salted σ) 0 []).evaluate h), y, true) := by
  have facts := along_facts (τ := τ) A B s [] [] 0 neat.regular nofun
  simp only [List.nil_append, exists_eq_left'] at facts
  obtain ⟨p, q, r, u, v, w, x⟩ := trail_form τ a b y s 0
  refine ⟨p, q _ neat.sends, r neat.even, fun C D => ⟨nofun, ?_⟩, few_telling fun t trees file e => w _ _ _ _ _ _ ((few_along τ a b s 0 once ⟨[], 0, []⟩ [] [] (neat.asks ..)).2 t trees file e), fun τ' C D l => ?_, fun h σ t T T' file long => ?_⟩
  · simp only [ite_self, Bool.false_eq_true, if_false]; exact x [] _ _ _ _ _ neat.regular
  · refine (u ..).trans ?_
    erw [facts.2.1]; simp [retold]
  obtain ⟨e, e'⟩ := facts.2.2.2 h σ [] long .nil
  simp only [telling, Strategy.salted, Strategy.run, evaluate_bind]
  refine (v h σ _ [] ..).trans ?_
  erw [e']
  simp only [code, List.filterMap_nil, List.flatMap_nil, List.append_nil, List.append_assoc]
  erw [e]; rfl
end FlashProve.Compiler.Kits
