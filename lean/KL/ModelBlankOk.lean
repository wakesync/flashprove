-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelBlankOk.lean: the plainest weights are valid, in each branch. -/
import KL.ModelBlank
import KL.ModelPackedTotal
import KL.NemAttend
import KL.NemRoute
import KL.NemFormat
import KL.MambaSums
import KL.LlamaTotal
import KL.WideValid
namespace KL.Ends
open Finset Spec Ints
variable {W : World} {b b' : Blank}

theorem Lies.mono (h : Lies b W) (s : b' ⊆ b) : Lies b' W := ⟨h.1, fun q m => h.2 q (s m)⟩
theorem Lies.at (h : Lies b W) {n vs a} (m : (n, vs, a) ∈ b) (small : ∀ e, |a.val W e| ≤ 2 ^ 100) {e} (he : Ok e) : W n (vs.map e) = a.val W e :=
  eq_of_small ((h.2 _ m).1 e he) (h.1 ..) ((small e).trans (by norm_num))
theorem Lies.zero (h : Lies b W) {n vs} (m : (n, vs, 0) ∈ b) (hn : vs.Nodup) : W n = 0 := funext fun l => by
  by_cases g : List.Forall₂ (· ≤ ·) l (tops vs)
  · obtain ⟨e, he, rfl⟩ := exists_env hn g; exact h.at m (by simp) he
  · exact (h.2 _ m).2 l g
def busy : List String := ["words/outer_eps", "words/inner_eps", "words/times", "words/routed_times", "words/silu_room", "words/routed_silu_room", "words/peak_room", "words/rule",
  "words/longest", "words/middle", "words/peak", "words/q_length", "words/k_length", "words/gates", "words/routed_gates", "words/grain", "words/routed_grain", "words/farthest", "words/routed_farthest", "words/peaks", "words/h_length"]
def span (key : String) : ℤ × ℤ := if key ∈ ["words/outer_eps", "words/inner_eps"] then (0, 2 ^ 37) else if key ∈ ["words/times", "words/routed_times"] then (5, 5)
  else if key ∈ ["words/silu_room", "words/routed_silu_room"] then (0, 2 ^ 52) else if key = "words/peak_room" then (0, 2 ^ 80) else if key = "words/rule" then (0, 1)
  else if key ∈ ["words/longest", "words/middle"] then (0, 2 ^ 40) else if key ∈ ["words/farthest", "words/routed_farthest"] then (0, 2 ^ 27 - 1) else if key ∈ busy then (0, 32) else 0
/-- What a layer holds. -/
structure Plain (w : Layer) (rs : List Range) : Prop where
  zero : ∀ key ∈ rs.map (·.key), key ∉ busy → w key = 0
  value : ∀ r ∈ rs, ∀ e, Ok e → w r.key (r.axes.map e) = (plain r.key).val 0 e
variable {w : Layer} {rs : List Range} (P : Plain w rs)
include P
omit P
theorem capped_zero {q : Cap} (z : w q.key = 0) (h : 0 ≤ q.cap) : q.Holds w := fun l _ => by simpa [Capped, gauged, z] using h

/-- A world with these weights and data, and no advice yet. -/
theorem based_of {D : Data} (small : ∀ n l, 2 * |W n l| < prime) (hD : ∀ q ∈ D, q.1.kind = .data ∧ (D.find? (·.1 = q.1)).map (·.2.1) = some q.2.1) (one : (D.map (·.1)).Nodup)
    (le : ∀ q ∈ D, ∀ l, List.Forall₂ (· ≤ ·) l q.2.1 → |q.2.2 l| ≤ 1) : ∃ V, Based D V ∧ V.weights = W.weights := by
  classical
  refine ⟨fun n l => if n.kind = .data then ((D.find? (·.1 = n)).map fun q => if List.Forall₂ (· ≤ ·) l q.2.1 then q.2.2 l else 0).getD 0 else W n l, ⟨fun n l => ?_, fun q m l hl => ?_⟩, rfl⟩
  · split_ifs; swap; · exact small ..
    cases f : D.find? (·.1 = n) <;> simp only [Option.map, Option.getD] <;> try split_ifs with c
    any_goals simp [prime]
    have := le _ (List.mem_of_find?_eq_some f) l c; omega
  · obtain ⟨q', f, -⟩ := Option.map_eq_some_iff.1 (hD q m).2
    obtain rfl : q' = q := List.inj_on_of_nodup_map one (List.mem_of_find?_eq_some f) m (by simpa using List.find?_some f)
    simp [(hD _ m).1, f, hl]
variable (S : Model) {H : Body.Honest}
theorem ends_valid (h : Lies S.endsBlank W) (v : H.Valid W.weights) (f : S.body.Format W.weights) (ok : S.embedding.1 ≤ 0 ∧ 0 ≤ S.embedding.2 ∧ S.head.1 ≤ 0 ∧ 0 ≤ S.head.2) : S.Valid H W.weights := by
  have a : W.weights 0 "embedding/lines" = 0 := h.zero (List.mem_append_left _ (.head _)) (by simp)
  have b : W.weights 0 "head/lines" = 0 := h.zero (List.mem_append_left _ (.tail _ (.head _))) (by simp)
  have c (g : S.framed) : W.weights 0 "head/unused" = 0 := h.zero (List.mem_append_right _ (by rw [if_pos g]; exact .head _)) (by simp)
  have d : 0 ≤ S.gain W.weights ∧ S.gain W.weights ≤ 127 := by
    unfold Model.gain; split_ifs with g; swap; · omega
    rw [show W.weights 0 "model/gain" = 0 from h.zero (List.mem_append_right _ (List.mem_append_right _ (by rw [if_pos g]; exact .head _))) (by simp)]; simp
  have k : S.cap W.weights = 0 := ite_eq_right_iff.2 fun g => congrFun (h.zero (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by rw [if_pos g]; exact .head _)))) (by simp)) _
  refine ⟨v, f, fun _ _ => ⟨⟨fun g => by simp [c g], fun g => by simp [c g], fun _ => ?_⟩, by simp [a, b, d, k, ok]⟩⟩
  split_ifs <;> simp [b]
theorem guard_blank (h : Lies S.guardBlank W) (v : 0 < S.vocabulary) : S.Shaped W.guard := by
  have a : W.guard 0 "safeguard/words" = 0 := h.zero (.head _) (by simp)
  have b : W.guard 0 "safeguard/steps" = 0 := h.zero (.tail _ (.head _)) (by simp)
  simp [Model.Shaped, Model.number, Model.figure, a, b, v, show 0 ≤ S.sunk by unfold Model.sunk; split <;> omega]
end KL.Ends
