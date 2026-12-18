-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The safeguards' format states that the committed rows fit. -/
import Direct.Format
import Direct.GuardSums
import Direct.Guarded
noncomputable section
namespace Readable.Format
open Direct Direct.Once Model
variable [Setting] [M : Outline] {steps words : Atom.V} {o : ℕ}

theorem makes_figures {c rows place word token : Axis} {onCard row first long less l} (w : words.Weight o) (e : words.axes = [c, rows, place, word])
    (n : [axis "limb" 5, place, word, c, rows, token].Nodup) (b : Bare [token]) (lt : row < rows.size) (room : first + 5 * token.size ≤ place.size * word.size) (h : ∀ θ, Has less θ fun _ => l) :
    Makes (figures.V words onCard row first token long less) fun a => 0 < token.size ∧ ∀ θ, Has a θ fun η =>
      (if η c = onCard then 1 else 0) * (figure (words.entry θ) (place.size * word.size * (rows.size * η c + row) + (first + 5 * η token)) - l) := by
  obtain ⟨-, x, p⟩ := e ▸ w.axes
  have bare {A : Axes} (s : A ⊆ axis "limb" 5 :: ([token] ++ [c, rows, place, word])) : Bare A := fun v m =>
    (List.mem_cons.1 (s m)).elim (· ▸ ⟨rfl, rfl⟩) fun m => (List.mem_append.1 m).elim (b v) (x v)
  have own := w.has; simp only [e] at own
  unfold figures.V; rw [e]; dsimp -zeta only; extract_lets limb entries next
  suffices rest : ∀ pick, 0 < token.size → (∀ θ, Has pick θ fun ξ => if index [place, word] ξ = entries.getD (index [token, limb] ξ) 0 then 1 else 0) → Makes (next pick) _ by
    split
    · exact (makes_mapOf (bare (by simp [limb])) (by simp [limb, entries, axis, mul_comm])).bind fun y hy => rest _ (hy.proper.2.2 _ (.head _)) hy.2
    · exact (makes_mapOf (bare (by simp [limb])) (by simp [limb, entries, axis, mul_comm])).bind fun y hy => (makes_mapOf (bare (by simp [limb])) (by simp [limb, entries, axis, mul_comm])).bind fun z hz =>
        have some := hy.proper.2.2 _ (.head _); rest _ some fun θ => ((hy.2 θ).mul (hz.2 θ)).congr fun η r => pick_short rfl some r (p _ (by simp))
  refine fun pick some k => (makes_numbers (bare (by simp [limb])) (by simp)).bind fun y hy => (makes_marks (bare (by simp))).bind fun z hz => .pure ⟨some, fun θ =>
    ((hz.2 θ).mul (((((hy.2 θ).mul (k θ)).mul ((own θ).fix ⟨List.nodup_singleton rows, bare (by simp), by simpa using p rows (by simp)⟩)).summed
      (n.sublist (by simp [limb])) (bare (by simp [limb]))).sub (h θ))).congr fun η r => ?_⟩
  rw [← figure_val rfl some r n lt room]; simp only [index_one, decide_eq_true_eq]; rfl
/-- **The safeguards' format**, with the arguments of guardProof. -/
theorem Adds.safeguards (fit : guardFits) (v : 0 < M.terms.vocabulary) {given} (g : given steps ∧ given words) (w : words.Weight o)
    (axes : [steps.axes, words.axes] = guardRows.1.map fun x => x.rows ++ x.columns) :
    let columns := guardLayout.parts[1]!.2; let lines := volume guardLines / M.cards; let start := (layers + 1) % lines * volume channels
    Adds given (fun θ => (steps.entry θ, words.entry θ)) (safeguards.V steps words ((layers + 1) / lines) (start / columns) (start % columns + 2 * 5))
      (fun _ => True) fun z => RowsFit z.1 z.2 := by
  obtain ⟨columns, _, _, ⟨-, p, le⟩, ⟨-, room⟩, -, whole, lines⟩ := guard_form fit
  obtain ⟨-, ⟨c, -⟩, -, -, -, -, numbers⟩ := of_decide_eq_true fit
  have a : guardLayout.parts[0]! = (stepRows, rowWords) := rfl
  have b : guardLayout.parts[1]! = (1, columns) := congrArg (·[1]!) p
  simp only [guardRows, a, b, max_eq_left le, List.map, List.cons_append, List.nil_append, List.cons.injEq, and_true] at axes
  simp only [b, lines, c, Nat.mul_div_cancel _ (show 0 < 8 by omega)]
  have on : (layers + 1) / ((layers + 9) / 8) < card.size := (Nat.div_lt_of_lt_mul (by omega)).trans_eq c.symm
  have near := Nat.mul_le_mul_right (volume channels) (Nat.succ_le_of_lt (Nat.mod_lt (layers + 1) (show 0 < (layers + 9) / 8 by omega))); rw [Nat.succ_mul] at near
  have fig (u j) : figureAt u j = figure u (rowWords * ((layers + 1) / ((layers + 9) / 8)) + ((layers + 1) % ((layers + 9) / 8) * volume channels + 5 * j)) := by simp only [figureAt, add_assoc]; rfl
  generalize (layers + 1) % _ * _ = start, (layers + 1) / _ = onCard at *
  rw [Nat.div_eq_of_lt (show start < columns by omega), Nat.mod_eq_of_lt (show start < columns by omega)]
  let at' (u j) := figure u (rowWords * onCard + (start + 5 * j))
  have read {name n j long less l} {P : Direct.F → Prop} (zero : P 0) (new : name ∉ ["limb", "guard_place", "guard_word", "card", "word_row"]) (few : j + n ≤ 3 + M.terms.question + M.terms.prompted.getD 0)
      (h : ∀ θ, Has less θ fun _ => l) {first} (e : first = start + 5 * j) : Makes (figures.V words onCard 0 first (axis name n) long less) fun a => 0 < n ∧ ∃ f : _ × _ → _,
        (∀ θ, Has a θ (f (steps.entry θ, words.entry θ))) ∧ ∀ z, (∀ η, InRange η → P (f z η)) ↔ ∀ k < n, P (at' z.2 (j + k) - l) := by
    refine (makes_figures w axes.2 (.of_map (·.name) (by simpa [axis, card, cardAxis, eq_comm] using new)) (by simp [Bare, axis]) one_pos (by simp only [axis, whole]; omega) h).mono fun a k => ⟨k.1,
      fun z η => (if η card = onCard then 1 else 0) * (figure z.2 (rowWords * η card + (first + 5 * η (axis name n))) - l), fun θ => by simpa only [axis, whole, one_mul, add_zero] using k.2 θ, fun z => ?_⟩
    refine (on_card (f := fun a k => figure z.2 (rowWords * a + (first + 5 * k)) - l) k.1 zero on fun x => new (by simp [show name = "card" from (congrArg (·.name) x).symm])).trans ?_
    simp only [at', e, mul_add, add_assoc]; rfl
  have zero : Among 0 (M.terms.vocabulary - 1) 0 := ⟨0, le_rfl, by omega, Int.cast_zero.symm⟩
  have none (θ) : Has 0 θ fun _ => 0 := (Has.number (c := 0) (by simp)).congr (by simp)
  have tokens {a} {f : _ × _ → Place → _} {C : _ → Prop} (k : (∀ θ, Has a θ (f (steps.entry θ, words.entry θ))) ∧ ∀ z, (∀ η, InRange η → Among 0 (M.terms.vocabulary - 1) (f z η)) ↔ C z) :=
    (between (given := given) (least := 0) (most := M.terms.vocabulary - 1) (room := max (M.terms.vocabulary - 1) (2 ^ 14)) k.1 (by omega) (by simp)).congr fun _ => k.2 _
  let C (j n) (z : (ℕ → Direct.F) × _) := ∀ k < n, Among 0 (M.terms.vocabulary - 1) (at' z.2 (j + k) - 0)
  let D (x : ℕ) (z : (ℕ → Direct.F) × _) := (∀ k < 1, at' z.2 (3 + M.terms.question + k) - x = 0) ∧ True
  let E (n z) := C (3 + M.terms.question) n z ∧ (∀ x ∈ M.terms.start.toList, D x z) ∧ True
  unfold safeguards.V
  refine ((member (t := Prod.fst) g.1 fun _ => rfl).bind fun _ _ => (member (t := Prod.snd) g.2 fun _ => rfl).bind
    (D := fun z => C 2 M.terms.question z ∧ (∀ n ∈ M.terms.prompted.toList, E n z) ∧ True) fun _ _ => ?_).congr fun θ => ?_
  · refine made (read (j := 2) zero (by simp) (by omega) none rfl) fun _ ⟨_, _, k⟩ => bind (tokens k) fun _ _ => bind (forIn (Q := fun _ => True) fun n m => ?_) fun _ _ => pure trivial
    have z : M.terms.prompted.getD 0 = n := by rw [Option.mem_toList.1 m]; rfl
    refine made (read (j := 3 + M.terms.question) zero (by simp) (by omega) none (by omega)) fun _ ⟨_, _, k⟩ =>
      bind (tokens k) fun _ _ => bind (forIn (Q := fun _ => True) fun x _ => ?_) fun _ _ => pure ⟨rfl, trivial⟩
    refine made (makes_numbers (by simp [Bare, axis]) fun _ => rfl) fun y hy => ?_
    exact made (read (j := 3 + M.terms.question) (l := x) (P := (· = 0)) rfl (by simp) (by omega) (fun θ => (hy.2 θ).congr fun η r => by
      simp [Nat.lt_one_iff.1 (r (axis "first_token" 1) one_pos)]) (by omega)) fun _ ⟨_, _, k⟩ => bind ((rule k.1).congr fun _ => k.2 _) fun _ _ => pure ⟨rfl, trivial⟩
  simp only [axes, volume_cons, volume_nil, axis, whole, mul_one, one_mul, sub_zero, and_true, Option.mem_toList, show card.size = 8 from c, C, D, E, Nat.lt_one_iff, forall_eq, add_zero, sub_eq_zero]
  rw [show at' = figureAt from funext₂ fun u j => (fig u j).symm]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩
end Readable.Format
