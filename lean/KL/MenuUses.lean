-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuUses.lean: all tensors of a class with their rooms, and the masks and switches under which matrices are live. -/
import KL.MenuNarrow
import KL.SpecGates
namespace KL.Menu
open Spec Function
/-- An index runs over all entries, over those of a mask, or over parts and groups. -/
inductive Extent | all (n : ℕ) | masked (layer : ℕ) (mask : String) (n : ℕ) | two (layer : ℕ) (parts groups : String)
namespace Extent
def Open (w : Tensors) : Extent → ℕ → Prop
  | all n, x => x < n | masked i m n, x => x < n ∧ w i m [x] ≠ 0 | two i p g, x => x < 256 ∧ w i p [x / 64] ≠ 0 ∧ w i g [x % 64] ≠ 0
def top : Extent → ℕ | all n | masked _ _ n => n - 1 | two .. => 255
def vars (j : ℕ) : Extent → List Var | two .. => [⟨3, 2 * j⟩, ⟨63, 2 * j + 1⟩] | s => [⟨s.top, 2 * j⟩]
def gates (j : ℕ) : Extent → Gates
  | all _ => [] | masked i m n => [(⟨.weight, i, m⟩, [.on [⟨n - 1, 2 * j⟩]])] | two i p g => [(⟨.weight, i, p⟩, [.on [⟨3, 2 * j⟩]]), (⟨.weight, i, g⟩, [.on [⟨63, 2 * j + 1⟩]])]
def laid : List Extent → List Ix × Gates | [] => ([], []) | s :: l => (.on (s.vars l.length) :: (laid l).1, s.gates l.length ++ (laid l).2)
theorem opened {w : Tensors} : ∀ {s l}, List.Forall₂ (Open w) s l → List.Forall₂ (· ≤ ·) l (s.map top) ∧ ∃ e, Ok e ∧ ∀ e' : Env, (∀ v, v.name < 2 * s.length → e' v = e v) → vals e' (laid s).1 = l ∧ (laid s).2.Open w e'
  | [], [], _ => ⟨.nil, _, ok_zero, fun _ _ => ⟨rfl, nofun⟩⟩
  | s :: r, x :: l, .cons h k => by
    obtain ⟨a, e, he, b⟩ := opened k
    have low {e' : Env} {u v i j} (c : ∀ y, y.name < 2 * (s :: r).length → e' y = update (update e ⟨u, 2 * r.length⟩ i) ⟨v, 2 * r.length + 1⟩ j y) :
        (vals e' (laid r).1 = l ∧ (laid r).2.Open w e') ∧ e' ⟨u, 2 * r.length⟩ = i ∧ e' ⟨v, 2 * r.length + 1⟩ = j :=
      ⟨b _ fun y m => by rw [c y (by simp; omega), update_of_ne (by rintro rfl; simp at m), update_of_ne (by rintro rfl; simp at m)], by rw [c _ (by simp)]; simp, by rw [c _ (by simp; omega)]; simp⟩
    cases s
    · exact ⟨.cons (Nat.le_sub_one_of_lt h) a, _, (he.update (v := ⟨_, _⟩) (Nat.le_sub_one_of_lt h)).update (v := ⟨0, _⟩) le_rfl, fun e' c => have := low c; ⟨by simp [laid, vars, top, this], this.1.2⟩⟩
    · exact ⟨.cons (Nat.le_sub_one_of_lt h.1) a, _, (he.update (v := ⟨_, _⟩) (Nat.le_sub_one_of_lt h.1)).update (v := ⟨0, _⟩) le_rfl, fun e' c => have := low c
        ⟨by simp [laid, vars, top, this], List.forall_mem_cons.2 ⟨by simpa [this] using h.2, this.1.2⟩⟩⟩
    have := h.1
    exact ⟨.cons (Nat.le_of_lt_succ h.1) a, _, (he.update (v := ⟨3, _⟩) (i := x / 64) (by simp; omega)).update (v := ⟨63, _⟩) (i := x % 64) (by simp; omega), fun e' c => have := low c
      ⟨by simp [laid, vars, this, Nat.div_add_mod], List.forall_mem_cons.2 ⟨by simpa [this] using h.2.1, List.forall_mem_cons.2 ⟨by simpa [this] using h.2.2, this.1.2⟩⟩⟩⟩
end Extent
open _root_.KL.Menu.Extent
/-- By switch, the keys with their indices. -/
abbrev Uses := List (String × List (String × List Extent))
attribute [local instance] Depth.reach
variable [Depth]
def intsUses (i : ℕ) : Uses := let channel := masked 0 "mask/d0*" 8192; let query := masked 0 "mask/query*" 16; let head := [masked 0 "mask/head0*" 32, all 2, all 64]; let own := [two i "mask/dense*" "mask/dense_groups*", all 128]; let expert := masked 0 "live/experts" 512; let routed := [masked 0 "mask/routed0*" 64, all 128]
  [("ints/block", [("q", query :: head ++ [all 3, channel]), ("k", head ++ [all 3, channel]), ("first_k", head), ("v", head ++ [all 3, channel]), ("first_v", head), ("o", channel :: query :: head), ("gate", own ++ [all 2, channel]), ("up", own ++ [all 2, channel]), ("down", channel :: own)]), ("ints/experts", [("router", [expert, channel]), ("routed_gate", expert :: routed ++ [all 2, channel]), ("routed_up", expert :: routed ++ [all 2, channel]), ("routed_down", expert :: channel :: routed)])]
def superUses (i : ℕ) : Uses := let channel := masked 0 "mask/d0*" 8192; let group := masked 0 "mask/group*" 8; let state := [group, all 2, all 128]; let head := [group, masked 0 "mask/member0*" 16]; let query := masked 0 "mask/query0*" 16; let key := [masked 0 "mask/key_head*" 32, all 128]; let expert := [all 8, masked 0 "mask/expert*" 64]; let neuron := masked 0 "mask/m0*" (8192 / Depth.grain * Depth.grain); let shared := masked 0 "mask/s0*" 8192; let last (name : String) (inputs : List Extent) := [(name, channel :: inputs), (name ++ "_keep", [all 8]), (name ++ "_least", [all 8])]
  [("super/state_space", [("x", head ++ [all 64, all 3, channel]), ("x_taps", head ++ [all 64, all 4]), ("x_bias", head ++ [all 64]), ("bc", state ++ [all 3, channel]), ("bc_taps", state ++ [all 4]), ("bc_bias", state), ("z", head ++ [all 64, all 3, channel]), ("z_scale", head ++ [all 64]), ("step", head ++ [all 3, channel]), ("step_scale", head), ("step_bias", head), ("rate", head), ("skip", head), ("floor", head)]), ("super/narrow", last "out" (head ++ [all 64])), ("super/wide", last "wide_out" (head ++ [all 64])), ("super/attention", last "o" (query :: key) ++ [ ("q", query :: key ++ [all 3, channel]), ("k", key ++ [channel]), ("v", key ++ [channel])]), ("super/experts", last "shared_down" [shared] ++ [ ("shared_down_scale", [channel]), ("shared_up", [shared, all 3, channel]), ("router", expert ++ [channel]), ("router_scale", expert), ("bonus", expert), ("expert_scale", expert), ("latent", [all 1024, channel]), ("up", expert ++ [neuron, masked i "mask/bytes*" 3, all 1024]), ("grade", expert ++ [neuron]), ("down", expert ++ [all 5, all 256, neuron]), ("routed_out", [channel, all 1024])])]
def wideUses (i : ℕ) : Uses := let channel := masked 0 "mask/d0*" 8192; let head := [masked 0 "mask/wide_head0*" 64, all 2, all 2, all 64]; let own := [two i "mask/wide/dense*" "mask/wide/dense_groups*", all 128]; let expert := masked 0 "mask/wide_expert*" 256; let routed := [masked 0 "mask/wide_group*" 64, all 128]
  [("wide/block", [("wide/q", head ++ [all 3, channel]), ("wide/k", head ++ [all 3, channel]), ("wide/first_k", head), ("wide/v", head ++ [all 3, channel]), ("wide/first_v", head), ("wide/o", channel :: head), ("wide/gate", own ++ [all 2, channel]), ("wide/up", own ++ [all 2, channel]), ("wide/down", channel :: own)]), ("wide/o", [("wide/second_o", channel :: head)]), ("wide/down", [("wide/second_down", channel :: own)]), ("wide/experts", [("wide/router", [expert, channel]), ("wide/routed_gate", expert :: routed ++ [all 2, channel]), ("wide/routed_up", expert :: routed ++ [all 2, channel]), ("wide/routed_down", expert :: channel :: routed)])]
/-- Keys with the number of entries on each axis. -/
abbrev Sizes := List (String × List ℕ)
def singles (l : List (String × ℕ)) : Sizes := l.flatMap fun q => ("words/" ++ q.1, [8]) :: (if q.2 ≤ 48 then [q.1] else [q.1 ++ "/low", q.1 ++ "/high"]).map ("ints/" ++ ·, [1])
def neuronWords (half : String) (n : ℕ) (more : List String) : Sizes := ("words/" ++ half ++ "silu", [n, 3, 43]) :: (["half_silu", "times", "gates", "grain", "farthest", "curve"] ++ more).map ("words/" ++ half ++ ·, [n])
def turnSizes (pair : List ℕ) : Sizes := (("", [32 * Reach.spans]) :: if Depth.fixed then [("within_", [32]), ("step_", []), ("span_", [Reach.spans])] else []).flatMap fun q => ["cos", "sin"].map ("words/" ++ q.1 ++ ·, q.2 ++ pair)
def wordRows (l : Sizes) : Sizes := l.map fun q => ("words/" ++ q.1, q.2)
def masked' (l : List (String × ℕ)) : Sizes := l.flatMap fun q => [("mask/" ++ q.1, [q.2]), ("mask/" ++ q.1 ++ "*", [q.2])]
/-- By switch, the words and the masks of one layer. -/
abbrev Words := List (String × Sizes)
def intsWords (i : ℕ) : Words := let norm := singles [("outer_eps", 90), ("gain", 44), ("longest", 56)]
  if i = 0 then [("ints/family", norm ++ (("live/experts", [512]) :: turnSizes [64] ++ if Depth.far then [("words/warm", [32]), ("model/ints/heats", [1])] else []))] else
  [("ints/block", norm ++ singles [("turns", 1), ("boost", 22), ("weight", 22), ("keep", 22), ("inner_eps", 90), ("root", 14), ("peak", 22), ("middle", 56), ("end", 56), ("cap", 44), ("inner_cap", 44), ("often", 16)] ++
    wordRows [("q", [16, 32, 64]), ("k", [32, 64]), ("o", [16, 32]), ("q_reach", [16, 32]), ("k_reach", [32]), ("q_length", [16, 32]), ("k_length", [32])] ++ neuronWords "" 256 ["counts"] ++ masked' [("dense", 4), ("dense_groups", 64)]),
   ("ints/experts", neuronWords "routed_" 64 ["counts"])]
def superWords (i : ℕ) : Words := if i = 0 then [("super/family", ["start_count", "start_epsilon/low", "start_epsilon/high", "group_epsilon"].map ("model/super/" ++ ·, [1]))] else [("super/experts", masked' [("bytes", 3)])]
def wideWords (i : ℕ) : Words := let norm := singles [("outer_eps", 90), ("gain", 44), ("longest", 56), ("outer_floor", 34)]; let own (l : Sizes) : Sizes := l.map fun q => ("wide/" ++ q.1, q.2)
  let further k := singles [(k ++ "_eps", 90), (k ++ "_target", 60), (k ++ "_root", 46)]
  if i = 0 then [("wide/family", own (norm ++ [("live/last", [8192]), ("words/roots", [2]), ("words/last", [16])] ++ turnSizes [2, 2, 64]))] else
  [("wide/block", own (norm ++ singles ([("still", 1), ("keep", 22), ("inner_eps", 90), ("inner_floor", 34), ("root", 14), ("peak", 22), ("middle", 56), ("end", 56), ("cap", 44), ("inner_cap", 44), ("often", 16), ("head_sum", 24),
      ("far_most", 38), ("h_length", 31), ("heads_root", 8), ("dense_root", 8), ("o_line", 16), ("down_line", 28), ("lift", 46), ("by_sigmoid", 22)] ++ ["q", "k", "o", "down"].flatMap fun k => [("plain_" ++ k, 20), (k ++ "_factor", 20)]) ++
    wordRows ([("pick", [2]), ("far", [Reach.spans, 64]), ("join", [64, 2, 2]), ("o", [64, 2]), ("bias", [256]), ("bonus", [256]), ("rule", [8, 8]), ("routed_silu", [64, 3, 43]), ("routed_times", [64]), ("routed_loudness", [64])] ++ ["q", "k"].flatMap fun k => [(k, [64, 2, 64]), (k ++ "_most", [64, 2]), (k ++ "_reach", [64, 2]), (k ++ "_length", [64, 2])]) ++
    neuronWords "" 256 ["loudness", "peaks"]) ++ masked' [("wide/dense", 4), ("wide/dense_groups", 64)]),
   ("wide/experts", own (singles [("flat", 1), ("loudest", 40), ("routed_down_line", 28)] ++ wordRows (("largest", [8]) :: ["half_silu", "gates", "grain", "farthest", "curve", "peaks"].map ("routed_" ++ ·, [64]))) ++ masked' [("wide/chosen", 8)]),
   ("wide/o", own (further "o" ++ singles [("aside", 22), ("second_o_line", 16)])), ("wide/down", own (further "down"))] ++
  ["q", "k"].map fun k => ("wide/" ++ k, own (further k ++ wordRows [(k ++ "_weights", [64, 2, 2, 64]), (k ++ "_together", [64, 2, 64, 2]), (k ++ "_least", [64, 2, 2, 64]), (k ++ "_squared", [64, 2])]))
/-- The families that members can have: the first layer of their matrices, these, and the words. -/
def stock : List (ℕ × (ℕ → Uses) × (ℕ → Words)) := (if Depth.ints then [(0, intsUses, intsWords)] else []) ++ (if Depth.super then [(256, superUses, superWords)] else []) ++ if Depth.broad then [(0, wideUses, wideWords)] else []
def outerWords : Sizes := [("embedding/lines", [tokens, 8192]), ("head/lines", [tokens, 3 * 8192]), ("head/unused", [tokens])] ++ numbers.map ("model/" ++ ·.1, [1])
/-- The model's masks, switches, common words and those of lines: layer, key and last indices. -/
def ungated (D : Llama.Dial) : List (ℕ × String × List ℕ) := let fs := nearby D
  (wide :: bytes :: fs.flatMap (·.masks 0)).flatMap (fun m => [(0, m.key, [m.coarse.top]), (0, m.key ++ "*", [m.axis.top])]) ++ (List.range (layers + 1)).flatMap (fun i => (switches fs i ++ if Depth.far ∧ Depth.ints ∧ i ≠ 0 then ["mask/ints/near", "mask/ints/far"] else []).map (i, ·, [0])) ++
  outerWords.map (fun q => (0, q.1, q.2.map (· - 1))) ++ ((narrowing D).getD []).filterMap fun | .word name .. => some (0, name, [0]) | _ => none
def words : List (ℕ × String × String × List ℕ) := stock.flatMap fun F => (List.range (layers + 1)).flatMap fun i => (F.2.2 i).flatMap fun x => x.2.map (i, x.1, ·)
/-- **All that isn't a matrix.** -/
def loose (D : Llama.Dial) : List (ℕ × String × List ℕ) := ungated D ++ words.map fun (i, _, k, l) => (i, k, l.map (· - 1))
def looseNames (D : Llama.Dial) : Std.HashSet (ℕ × String) := .ofList ((loose D).map fun q => (q.1, q.2.1))
def matrices : List (ℕ × ℕ × String × String × List Extent) := stock.flatMap fun F => (List.range layers).flatMap fun i => (F.2.1 (i + 1)).flatMap fun x => x.2.map (F.1 + (i + 1), i + 1, x.1, ·)
/-- **Matrices with their gates.** -/
def uses : List (Nm × List Ix × Gates) := matrices.map fun (n, i, s, k, l) => (⟨.weight, n, k⟩, (Extent.laid l).1, (⟨.weight, i, "mask/" ++ s⟩, [.num 0]) :: (Extent.laid l).2)
def shapes (D : Llama.Dial) : List (ℕ × String × List ℕ) := loose D ++ matrices.map fun (n, _, _, k, l) => (n, k, l.map top)
def unlaid (i : ℕ) : List String := (lacking i).filter fun s => Depth.far ∨ s ∉ ["ints/near", "ints/far"]
/-- What isn't laid is a switch, or lies under one, of a kind that the layer lacks. -/
def cutFits (D : Llama.Dial) : Bool := Depth.kinds = [] ∨ ((ungated D).all fun (n, k, t) => gone ⟨.weight, n, k⟩ → t = [0] ∧ k ∈ (unlaid n).map ("mask/" ++ ·)) ∧ (words.all fun (n, s, k, _) => gone ⟨.weight, n, k⟩ → s ∈ unlaid n) ∧
  matrices.all fun (n, i, s, k, _) => gone ⟨.weight, n, k⟩ → s ∈ unlaid i
def Dark (w : Tensors) : Prop := ∀ i, ∀ s ∈ unlaid i, w i ("mask/" ++ s) [0] = 0
/-- **An entry that isn't 0 lies in a word whose kind is on, in a matrix where it is live, or in a tensor without a gate.** -/
def Sparse (D : Llama.Dial) (w : Tensors) : Prop := ∀ n k l, w n k l ≠ 0 → (∃ t, (n, k, t) ∈ ungated D ∧ List.Forall₂ (· ≤ ·) l t) ∨ (∃ s t, (n, s, k, t) ∈ words ∧ w n ("mask/" ++ s) [0] ≠ 0 ∧ List.Forall₂ (· < ·) l t) ∨
  ∃ i s a, (n, i, s, k, a) ∈ matrices ∧ w i ("mask/" ++ s) [0] ≠ 0 ∧ List.Forall₂ (Open w) a l
omit [Depth] in
theorem below {l t : List ℕ} (h : List.Forall₂ (· < ·) l t) : List.Forall₂ (· ≤ ·) l (t.map (· - 1)) := List.forall₂_map_right_iff.2 (h.imp fun _ _ => Nat.le_sub_one_of_lt)
variable {D : Llama.Dial} {w : Tensors} (h : Sparse D w) {n k l} (z : w n k l ≠ 0)
include h z
theorem Sparse.cases : (∃ t, (n, k, t) ∈ loose D ∧ List.Forall₂ (· ≤ ·) l t) ∨ ∃ i s a, (n, i, s, k, a) ∈ matrices ∧ w i ("mask/" ++ s) [0] ≠ 0 ∧ List.Forall₂ (Open w) a l :=
  (or_assoc.2 (h n k l z)).imp_left fun | .inl ⟨_, m, o⟩ => ⟨_, List.mem_append_left _ m, o⟩ | .inr ⟨_, _, m, _, o⟩ => ⟨_, List.mem_append_right _ (List.mem_map_of_mem m), below o⟩
theorem Sparse.shaped : ∃ t, (n, k, t) ∈ shapes D ∧ List.Forall₂ (· ≤ ·) l t := (h.cases z).elim (.imp fun _ => .imp_left (List.mem_append_left _)) fun ⟨_, _, _, m, _, o⟩ => ⟨_, List.mem_append_right _ (List.mem_map_of_mem m), (opened o).1⟩
theorem Sparse.used (no : ¬(looseNames D).contains (n, k)) : ∃ q ∈ uses, q.1 = ⟨.weight, n, k⟩ ∧ ∃ e, Ok e ∧ vals e q.2.1 = l ∧ q.2.2.Open w e := by
  obtain ⟨t, m, -⟩ | ⟨_, _, _, m, s, o⟩ := h.cases z; · exact (no (by simpa [looseNames] using ⟨t, m⟩)).elim
  obtain ⟨e, he, b⟩ := (opened o).2; have := b e fun _ _ => rfl
  exact ⟨_, List.mem_map_of_mem m, rfl, e, he, this.1, List.forall_mem_cons.2 ⟨s, this.2⟩⟩
omit z in
theorem Sparse.gone (c : cutFits D) (d : Dark w) (g : gone ⟨.weight, n, k⟩) : w n k l = 0 := by_contra fun z => by
  obtain c | ⟨a, b, c⟩ := of_decide_eq_true c; · simp [Menu.gone, lacking, c] at g
  obtain ⟨_, m, o⟩ | ⟨_, _, m, o, -⟩ | ⟨_, _, _, m, o, -⟩ := h n k l z
  · obtain ⟨rfl, u⟩ := of_decide_eq_true (List.all_eq_true.1 a _ m) g; obtain ⟨s, u, rfl⟩ := List.mem_map.1 u; obtain _ | ⟨⟨⟩, ⟨⟩⟩ := o; exact z (d _ s u)
  exacts [o (d _ _ (of_decide_eq_true (List.all_eq_true.1 b _ m) g)), o (d _ _ (of_decide_eq_true (List.all_eq_true.1 c _ m) g))]
end KL.Menu
