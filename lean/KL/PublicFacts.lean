-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PublicFacts.lean: what a batch is granted of the public word under the key's root. -/
import KL.Guard
import KL.Start
namespace KL.Public
open RulesKit
variable {p : ℕ} [Big p]
/-- The rows and code that a fact names. -/
def spoken : Fact → Option (ℕ × Code) | .outside _ _ rows C | .isValue _ ⟨_, _, _, rows, C⟩ => some (rows, C) | _ => none
/-- **The check** of a fact's form. -/
def grants : Fact → Bool
  | .outside E z _ C => E = indexErrors ∧ z = indexZ ∧ C.exact
  | .isValue N ⟨E, A, z, _, C⟩ => [N, A, E, z] = [indexNought, indexNought, indexErrors, indexZ] ∧ C.exact
  | .implies [i] _ ⟨_, ⟨[⟨[], [⟨1, [], [(.leaf j, _)]⟩]⟩], []⟩⟩ => j = i ∧ (i = indexErrors ∨ i = indexNought)
  | _ => false
/-- Points that part the list, and part it from 0, make it near. -/
theorem near_of_pinned {pt : ℕ → ZMod p} {C : Code} (h : C.exact) (skip : C.skip = 0) {E z rows} (pos : 0 < rows) (a : outsideF pt E z rows C) (b : pinnedF pt 0 E z rows C) : Near pt E z rows C :=
  ⟨a, funext fun l => by
    unfold valueF clip; split; swap; rfl
    rename_i m; obtain ⟨x, hx, y, hy, rfl⟩ := In.two m
    dsimp only; split; swap; rfl
    rename_i e; exact b y (by omega) 0 _ e.choose_spec (fun _ _ => by simp [pastF]) _ (by have := (CodesKit.exact_iff.1 h).1; show x < _; omega) (skip.trans_le (Nat.zero_le _))⟩
theorem holds {G : Ground p} {σ : Leaves (ZMod p)} {f} (h : grants f) (nought : σ indexNought = 0) (near : ∀ q ∈ spoken f, Near G.pt (σ indexErrors) (σ indexZ) q.1 q.2)
    (plans : f.forPlans → σ indexErrors = 0) : f.Says G σ 0 := by
  unfold grants at h; split at h <;> simp only [decide_eq_true_eq, List.cons.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl, -⟩ := h; exact (near _ rfl).1
  · obtain ⟨⟨rfl, rfl, rfl, rfl, -⟩, -⟩ := h; exact nought.trans (by rw [nought]; exact (near _ rfl).2.symm)
  · obtain ⟨rfl, k⟩ := h
    refine fun τ _ _ same _ _ => ⟨List.forall_mem_singleton.2 (holds_zero.2 fun e _ => ?_), nofun⟩
    rw [same _ (.head _)]; rcases k with rfl | rfl
    exacts [congrFun (plans rfl) _, congrFun nought _]
theorem holds_plain {G : Ground p} {σ : Leaves (ZMod p)} {f} (h : grants f) (nought : σ indexNought = 0) (none : σ indexErrors = 0) : f.Says G σ 0 :=
  holds h nought (fun q m => none ▸ near_zero G.distinct (by
    unfold grants at h; split at h <;> simp only [decide_eq_true_eq, reduceCtorEq] at h <;> cases m
    exacts [h.2.2, h.2]) _ _) fun _ => none
end KL.Public
namespace KL
/-- The leaves that a key fills. -/
abbrev keyLeaves : List ℕ := [indexZ, indexErrors]
def Props.avoids (P : Props) : Bool := ∀ i ∈ P.ids, i ∉ keyLeaves
/-- **The check**: the function's tables, laws and rules and the facts on the string read none of them. -/
def Pair.unkeyed (S : Pair) : Bool := (∀ i ∈ S.index.made.map (·.1) ++ S.index.reads ++ S.config.own, i ∉ indexNought :: keyLeaves) ∧
  (∀ t ∈ S.batch.tables, t.rests.avoids ∧ ∀ i ∈ ids t.terms, i ∉ keyLeaves) ∧ (∀ L ∈ S.batch.laws, L.needs.avoids ∧ L.gives.avoids) ∧ (∀ R ∈ S.batch.rules, R.avoids) ∧
  ∀ f ∈ S.index.granted, Public.grants f ∨ ∀ i ∈ f.ids, i ∉ keyLeaves
/-- The rows and codes of which the granted facts speak. -/
def Index.words (I : Index) : List (ℕ × Code) := (I.granted.filter Public.grants).filterMap Public.spoken
end KL
