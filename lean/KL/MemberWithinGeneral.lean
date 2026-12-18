-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberWithinGeneral.lean: which table of angles each layer of int_general takes. -/
import KL.MemberWithinKit
import KL.EvalGeneral
import KL.MenuNeat
namespace KL.Eval.General
open Narrow
open Dsl (Value Model)
variable {X : Scope} {σ : String → Value}
/-- Without the variable of the other table. -/
def only (X : Scope) (σ : String → Value) (b : Bool) (x : String) : Value := match X.roles.lookup x with | some (.home h) => if h = table b then σ x else .list [] | _ => σ x
theorem only_homeless {b s t} (c : homeless X s) (h : Admits σ s t) : Admits (only X σ b) s t := admits_congr s (fun x m => by
  have := List.all_eq_true.1 c x m; unfold only; split; exacts [by simp_all, rfl]) h
theorem attention_picks {n l} {A : Attention} (c : plainBlock X (.node n l)) (h : Admits σ (.node n l) A.written) :
    ∃ b, (∀ R ∈ A.pos, ∃ x, X.roles.lookup x = some (.home (table b)) ∧ σ x = R.written) ∧ Admits (only X σ b) (.node n l) A.written := by
  obtain ⟨rfl, keys, h⟩ := node_admits h
  replace c k (m : k ∈ l.map (·.1)) : (if k = "pos" then ((Value.node "Attention" l).field k).alternatives.all (turning X) else homeless X ((Value.node "Attention" l).field k)) = true := by
    obtain ⟨q, u, rfl⟩ := List.mem_map.1 m; exact List.all_eq_true.1 c q u
  obtain ⟨a, m, z⟩ := alt_admits (h "pos"); have t := List.all_eq_true.1 (c "pos" (by rw [keys]; simp)) a m
  have p : A.written.field "pos" = A.pos.elim (.word "none") (·.written) := by simp [Attention.written, Value.field, List.lookup_cons]
  suffices ∃ b, (∀ R ∈ A.pos, ∃ x, X.roles.lookup x = some (.home (table b)) ∧ σ x = R.written) ∧ Admits (only X σ b) a (A.written.field "pos") from this.imp fun b => .imp_right fun y =>
    of_fields (by simp) keys fun k u => if e : k = "pos" then by subst e; exact of_alt y m else only_homeless ((if_neg e).symm.trans (c k (keys ▸ u))) (h k)
  change Admits σ a (A.written.field "pos") at z; unfold turning at t; split at t
  · obtain ⟨⟨b, r⟩, t⟩ := of_decide_eq_true t; rw [Admits] at z
    exact ⟨b, fun R u => ⟨_, r, by rw [← z.1, p, Option.mem_def.1 u]; rfl⟩, by rw [Admits]; exact ⟨by simp only [only, r, if_true, z.1], only_homeless t z.2⟩⟩
  obtain rfl := of_decide_eq_true t; simp only [Admits] at z ⊢
  exact ⟨false, fun R (u : A.pos = some R) => (by rw [p, u] at z; cases z), z⟩
theorem tiled_only {n l b} {M : TiledMLP} (c : plainBlock X (.node n l)) (h : Admits σ (.node n l) M.written) : Admits (only X σ b) (.node n l) M.written := by
  obtain ⟨rfl, keys, h⟩ := node_admits h
  replace c k (m : k ∈ l.map (·.1)) : Admits (only X σ b) ((Value.node "TiledMLP" l).field k) (M.written.field k) := by
    have n : k ≠ "pos" := by rintro rfl; rw [keys] at m; simp at m
    obtain ⟨q, u, rfl⟩ := List.mem_map.1 m; exact only_homeless ((if_neg n).symm.trans (List.all_eq_true.1 c q u)) (h _)
  rw [keys] at c; exact of_fields (by simp) keys c
/-- **Each layer takes one table**, and its text admits it without the other table's variable. -/
theorem picks {m : Model} {N : Network scheme} {rope : Bool → RoPE} (c : turnsPlain X m) (h : AdmitsLayers σ m.layers (N.layers.map (.list <| ·.map scheme.written)))
    (forms : ∀ layer ∈ N.layers, ∃ A M, layer = [.attention A, .tiledMLP M] ∧ ∀ R ∈ A.pos, ∃ a, R.written = (rope a).written) :
    ∃ (f : Bool → Bool) (pick : ℕ → Bool), ∃ s ∈ m.layers.alternatives, Deep s N.layers.length ∧ ∀ i A M, N.layers[i]? = some [.attention A, .tiledMLP M] →
      (∀ R ∈ A.pos, R.written = (rope (f (pick i))).written) ∧ ∃ τ : String → Value, (∀ x step, X.roles.lookup x = some (.word step) → τ x = σ x) ∧
      (∀ x h, X.roles.lookup x = some (.home h) → h ≠ table (pick i) → τ x = .list []) ∧ Admits τ (layerAt s i) (.list [A.written, M.written]) := by
  classical
  obtain ⟨one, c⟩ := of_decide_eq_true c; obtain ⟨-, s, a, deep, -, h⟩ := piles_ok c h; rw [List.length_map] at deep
  have each i : ∃ b, ∀ A M, N.layers[i]? = some [.attention A, .tiledMLP M] → (∀ R ∈ A.pos, ∃ x, X.roles.lookup x = some (.home (table b)) ∧ σ x = R.written) ∧ Admits (only X σ b) (layerAt s i) (.list [A.written, M.written]) := by
    by_cases lt : i < N.layers.length; swap; · exact ⟨false, fun _ _ e => absurd (List.getElem?_eq_some_iff.1 e).1 lt⟩
    obtain ⟨A, M, e, -⟩ := forms _ (List.getElem_mem lt); obtain ⟨c, h⟩ := h i (by simpa); rw [List.getElem_map, e] at h
    obtain ⟨_, c, _ | ⟨x, _ | ⟨y, ⟨⟩⟩⟩, -, h⟩ := blocks_admit c h
    obtain ⟨-, ⟨_, _, rfl⟩, u⟩ := c _ (.head _); obtain ⟨-, ⟨_, _, rfl⟩, v⟩ := c _ (.tail _ (.head _)); obtain ⟨b, r, x⟩ := attention_picks u x
    refine ⟨b, fun _ _ z => ?_⟩; rw [List.getElem?_eq_getElem lt, e] at z; cases z; exact ⟨r, h _ _ (.cons x (.cons (tiled_only v y) .nil))⟩
  choose pick each using each
  refine ⟨fun b => ∃ x, X.roles.lookup x = some (.home (table b)) ∧ σ x = (rope true).written, pick, s, a, deep, fun i A M e => ⟨fun R u => ?_, _, fun x _ r => by simp only [only, r], fun x h r n => by simp only [only, r, if_neg n], (each i A M e).2⟩⟩
  obtain ⟨x, r, z⟩ := (each i A M e).1 R u; obtain ⟨_, _, ⟨⟩, k⟩ := forms _ (List.mem_of_getElem? e); obtain ⟨b, k⟩ := k R u
  by_cases y : ∃ x, X.roles.lookup x = some (.home (table (pick i))) ∧ σ x = (rope true).written
  · simp only [y, decide_true]; obtain ⟨x', r', y⟩ := y
    obtain ⟨⟩ := List.inj_on_of_nodup_map one (List.mem_filter.2 ⟨of_lookup r, rfl⟩) (List.mem_filter.2 ⟨of_lookup r', rfl⟩) rfl; exact z.symm.trans y
  simp only [y, decide_false]; cases b; exacts [k, absurd ⟨x, r, z.trans k⟩ y]
end KL.Eval.General
