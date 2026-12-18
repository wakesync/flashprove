-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ChatPieces.lean: a text that can't be proved meets the safeguard in pieces (spec/ENDS.md, section 8; functions/ends/shape.py). -/
import KL.Request
namespace KL.Chat
open KL.Ends
/-- Where windows begin: at each step under the last, and at the last. -/
def starts (last step : ℕ) : List ℕ := (List.range ((last + step - 1) / step)).map (· * step) ++ [last]
/-- The window from a on, of a text whose prompt has P tokens, as prompt and reply. -/
def window (start width P : ℕ) (text : List ℕ) (a : ℕ) : List ℕ × List ℕ := let w := (text.drop a).take width; let k := min (P - a) (width - 1)
  (start :: w.take k, if P ≤ a + k then w.drop k else [0])
/-- The prompt without the model's first token. -/
def bare (start : ℕ) (prompt : List ℕ) : List ℕ := if prompt.head? = some start then prompt.tail else prompt
/-- **The pieces**, of at most so many tokens. -/
def cut (start most : ℕ) (prompt reply : List ℕ) : List (List ℕ × List ℕ) := let p := bare start prompt; let text := p ++ if reply = [] then [0] else reply
  (starts (text.length - (most - 1)) (3 * (most - 1) / 4)).map (window start (most - 1) p.length text)
/-- The longest run that always lies in one piece, a quarter of a window. -/
def overlap (most : ℕ) : ℕ := most - 1 - 3 * (most - 1) / 4
/-- The request is this piece: greedy, and marked if there are several. -/
def IsPiece (several : Prop) (x : List ℕ × List ℕ) (r : Request) : Prop := r.text = x.1 ++ x.2 ∧ r.promptLength = x.1.length ∧ r.temperature = 0 ∧ (r.piece ↔ several)
theorem starts_le {last step a} (h : a ∈ starts last step) : a ≤ last := by
  simp only [starts, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at h
  obtain ⟨i, h, rfl⟩ | rfl := h; swap; rfl
  have := (Nat.mul_le_mul_right step (Nat.succ_le_of_lt h)).trans (Nat.div_mul_le_self ..); rw [Nat.succ_mul] at this; omega
theorem starts_near {last step} (s : 0 < step) (i : ℕ) : ∃ a ∈ starts last step, a ≤ i ∧ (a = last ∨ i < a + step) := by
  by_cases h : last ≤ i; · exact ⟨last, by simp [starts], h, .inl rfl⟩
  have := Nat.div_add_mod' i step; have := Nat.mod_lt i s
  refine ⟨i / step * step, List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 ?_)), by omega, .inr (by omega)⟩
  exact (Nat.le_div_iff_mul_le s).2 (by rw [Nat.succ_mul]; omega)
theorem starts_one {last step} (s : 0 < step) : 1 < (starts last step).length ↔ 0 < last := by
  simp only [starts, List.length_append, List.length_map, List.length_range, List.length_singleton, lt_add_iff_pos_left, Nat.div_pos_iff]; omega
theorem infix_run {l : List ℕ} {a n i k} (h : a ≤ i) (h' : i + k ≤ a + n) : (l.drop i).take k <:+: (l.drop a).take n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.drop_drop, show (List.drop d (l.drop a)).take k = (((l.drop a).take n).drop d).take k by rw [List.drop_take, List.take_take, min_eq_left (by omega)]]
  exact (List.take_prefix ..).isInfix.trans (List.drop_suffix ..).isInfix
theorem run_of {l m : List ℕ} (h : l <:+: m) : ∃ i, i + l.length ≤ m.length ∧ ∀ x y : List ℕ, l = ((x ++ m ++ y).drop (x.length + i)).take l.length := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨s.length, by simp, fun x y => by rw [← List.length_append, show x ++ (s ++ l ++ t) ++ y = x ++ s ++ (l ++ (t ++ y)) by simp, List.drop_left, List.take_left]⟩
variable {start most : ℕ} {prompt reply l : List ℕ}
/-- **Every short run of the prompt lies in the prompt of a piece, and every one of the reply in the reply of a piece.** -/
theorem cut_covers (wide : 3 ≤ most) (short : l.length ≤ overlap most) :
    (l <:+: bare start prompt → ∃ x ∈ cut start most prompt reply, l <:+: x.1.tail) ∧ (l <:+: reply → ∃ x ∈ cut start most prompt reply, l <:+: x.2) := by
  unfold cut overlap at *; generalize bare start prompt = p; dsimp only
  generalize hw : most - 1 = w at *; generalize hr : (if reply = [] then [0] else reply) = r
  have r0 : 0 < r.length := by subst hr; split_ifs with h; exacts [one_pos, List.length_pos_iff.2 h]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, m, e⟩ := run_of h
    obtain ⟨a, ha, a1, a2⟩ := starts_near (last := (p ++ r).length - w) (step := 3 * w / 4) (by omega) i
    refine ⟨_, List.mem_map_of_mem ha, ?_⟩
    rw [window, List.tail_cons, List.take_take, e [] r, List.nil_append, List.length_nil, zero_add]
    exact infix_run a1 (by simp only [List.length_append] at a2; omega)
  · by_cases z : l = []; · exact ⟨_, List.mem_map_of_mem (List.mem_append_right _ (.head _)), z ▸ List.nil_infix⟩
    obtain rfl : reply = r := by rw [← hr, if_neg]; rintro rfl; exact z (List.infix_nil.1 h)
    obtain ⟨i, m, e⟩ := run_of h
    obtain ⟨a, ha, a1, a2⟩ := starts_near (last := (p ++ reply).length - w) (step := 3 * w / 4) (by omega) (p.length + i)
    refine ⟨_, List.mem_map_of_mem ha, ?_⟩
    simp only [List.length_append] at a2
    rw [window, if_pos (by omega), List.drop_take, List.drop_drop, e p [], List.append_nil]
    exact infix_run (by omega) (by omega)
/-- There are several pieces just if the text is too long for one. -/
theorem cut_several (wide : 3 ≤ most) : cut start most prompt reply ≠ [] ∧ (1 < (cut start most prompt reply).length ↔ most ≤ (bare start prompt).length + max reply.length 1) := by
  refine ⟨by simp [cut, starts], ?_⟩
  rw [cut, List.length_map, starts_one (by omega), List.length_append]; split_ifs with h
  · simp only [h, List.length_singleton, List.length_nil]; omega
  · have := List.length_pos_iff.2 h; omega
/-- **Each piece is a valid request**, so an honest prover can serve it. -/
theorem cut_valid {Z : Terms} (wide : 3 ≤ most) (room : most + Z.question ≤ Z.rows) (first : ∀ s ∈ Z.start, s = start) (one : ∀ n ∈ Z.prompted, n + most + Z.question ≤ promptRows Z.rows) (free : Z.shut ≠ 0 → most + Z.added ≤ Z.shut) (known : ∀ y ∈ 0 :: start :: prompt ++ reply, y < Z.vocabulary) {x several r}
    (m : x ∈ cut start most prompt reply) (is : IsPiece several x r) : r.Valid Z := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
  have la := starts_le ha
  have sub : ∀ y ∈ bare start prompt ++ if reply = [] then [0] else reply, y < Z.vocabulary := fun y m => known y (by
    unfold bare at m; rcases List.mem_append.1 m with m | m <;> split_ifs at m <;> first | (have := List.mem_of_mem_tail m; simp [*]) | simp_all)
  generalize bare start prompt = p at *; generalize hr : (if reply = [] then [0] else reply) = t at *
  have r0 : 0 < t.length := by subst hr; split_ifs with h; exacts [one_pos, List.length_pos_iff.2 h]
  obtain ⟨e, n, c, -⟩ := is
  have w (y) (m : y ∈ ((p ++ t).drop a).take (most - 1)) := sub y (List.mem_of_mem_drop (List.mem_of_mem_take m))
  simp only [window] at e n
  have len : r.length ≤ most := by simp only [Request.length, e, List.length_append] at *; split_ifs <;> simp only [List.length_cons, List.length_take, List.length_drop, List.length_append, List.length_nil] <;> omega
  refine ⟨by simp [n], ?_, by omega, fun y m => ?_, ⟨fun s h => by simp [Request.token, e, first s h], fun k h => by have := one k h; omega⟩, by omega, fun k => by have := free k; omega⟩
  · simp only [Request.length, e, n, List.length_append, lt_add_iff_pos_right] at *; split_ifs <;> simp; omega
  · rw [e, List.cons_append, List.mem_cons, List.mem_append] at m
    obtain rfl | m | m := m; exacts [known _ (by simp), w _ (List.mem_of_mem_take m), by split_ifs at m; exacts [w _ (List.mem_of_mem_drop m), known _ (by simp_all)]]
end KL.Chat
