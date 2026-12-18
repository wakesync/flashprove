-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/RegexFacts.lean: the search by derivatives decides whether an expression occurs in a text.
-/
import Language.Regex

set_option autoImplicit false

namespace StatementLanguage.Regex

theorem Steps.le {step : Nat → Nat → Prop} (rising : ∀ i j, step i j → i ≤ j) : ∀ {k i j : Nat}, Steps step k i j → i ≤ j
  | 0, _, _, h => Nat.le_of_eq h
  | _ + 1, _, _, ⟨_, first, rest⟩ => Nat.le_trans (rising _ _ first) (Steps.le rising rest)

theorem Steps.pad {step : Nat → Nat → Prop} {i j k : Nat} (stay : step i i) (h : Steps step k i j) : ∀ n, Steps step (k + n) i j
  | 0 => h
  | n + 1 => ⟨i, stay, Steps.pad stay h n⟩

theorem Steps.stay {step : Nat → Nat → Prop} {i : Nat} (fixed : ∀ j, step i j → j = i) : ∀ {k j : Nat}, Steps step k i j → j = i
  | 0, _, h => h.symm
  | _ + 1, _, ⟨x, first, rest⟩ => by cases fixed x first; exact Steps.stay fixed rest

/-- The first step that moves. -/
theorem Steps.firstMove {step : Nat → Nat → Prop} (rising : ∀ i j, step i j → i ≤ j) {i j : Nat} (moves : i < j) :
    ∀ {k : Nat}, Steps step k i j → ∃ m x, m < k ∧ i < x ∧ step i x ∧ Steps step m x j ∧ (m + 1 = k ∨ step i i)
  | 0, h => absurd h (Nat.ne_of_lt moves)
  | k + 1, ⟨x, first, rest⟩ => by
    rcases Nat.lt_or_eq_of_le (rising _ _ first) with lt | rfl
    · exact ⟨k, x, Nat.lt_succ_self _, lt, first, rest, .inl rfl⟩
    · obtain ⟨m, y, hm, hy, step', rest', _⟩ := Steps.firstMove rising moves rest
      exact ⟨m, y, Nat.lt_succ_of_lt hm, hy, step', rest', .inr first⟩

variable {text : List Nat}

theorem Matches.le : ∀ {e : Regex} {i j : Nat}, Matches text e i j → i ≤ j
  | .empty, _, _, h => Nat.le_of_eq h
  | .symbols _, _, _, h => by have := h.1; omega
  | .anchor _, _, _, h => Nat.le_of_eq h.1
  | .sequence _ _, _, _, ⟨_, first, second⟩ => Nat.le_trans first.le second.le
  | .choice _ _, _, _, h => h.elim (·.le) (·.le)
  | .repeated _ _ _, _, _, ⟨_, _, _, steps⟩ => steps.le fun _ _ h => h.le

theorem Matches.atEnd {i : Nat} (past : text[i]? = none) : ∀ {e : Regex} {j : Nat}, Matches text e i j → j = i
  | .empty, _, h => h.symm
  | .symbols _, _, ⟨_, _, h, _⟩ => by rw [past] at h; cases h
  | .anchor _, _, h => h.1.symm
  | .sequence _ _, _, ⟨_, first, second⟩ => by cases first.atEnd past; exact second.atEnd past
  | .choice _ _, _, h => h.elim (·.atEnd past) (·.atEnd past)
  | .repeated _ _ _, _, ⟨_, _, _, steps⟩ => steps.stay fun _ h => h.atEnd past

theorem nullable_iff (i : Nat) (e : Regex) : e.nullable (.of (before text i)) (.of text[i]?) = true ↔ Matches text e i i := by
  induction e with
  | empty => simp [nullable, Matches]
  | symbols ranges => simp [nullable, Matches]
  | anchor condition => simp [nullable, Matches]
  | sequence first second ih₁ ih₂ =>
    simp only [nullable, Matches, Bool.and_eq_true, ih₁, ih₂]
    refine ⟨fun h => ⟨i, h⟩, fun ⟨x, h₁, h₂⟩ => ?_⟩
    cases Nat.le_antisymm h₁.le h₂.le
    exact ⟨h₁, h₂⟩
  | choice first second ih₁ ih₂ => simp only [nullable, Matches, Bool.or_eq_true, ih₁, ih₂]
  | repeated body least most ih =>
    simp only [nullable, Matches, Bool.and_eq_true, Bool.or_eq_true, ih, beq_iff_eq, Option.all_eq_true_iff_get]
    constructor
    · rintro ⟨bounded, h⟩
      refine ⟨least, Nat.le_refl _, fun n hn => by subst hn; simpa using bounded, ?_⟩
      rcases h with rfl | h
      · rfl
      · simpa using Steps.pad (k := 0) h rfl least
    · rintro ⟨k, low, high, steps⟩
      refine ⟨?_, ?_⟩
      · cases most with
        | none => simp
        | some n => simpa using Nat.le_trans low (high n rfl)
      · cases k with
        | zero => exact .inl (by omega)
        | succ k =>
          obtain ⟨x, first, rest⟩ := steps
          cases Nat.le_antisymm first.le (rest.le fun _ _ h => h.le)
          exact .inr first

theorem matches_andThen {first second : Regex} {i j : Nat} :
    Matches text (andThen first second) i j ↔ ∃ x, Matches text first i x ∧ Matches text second x j := by
  unfold andThen
  split
  · subst first; simp [Matches]
  · rfl

theorem derivatives_iff {i s : Nat} (next : text[i]? = some s) (e : Regex) :
    ∀ j, (∃ d ∈ e.derivatives (.of (before text i)) s, Matches text d (i + 1) j) ↔ i < j ∧ Matches text e i j := by
  have null := nullable_iff (text := text) i
  rw [next] at null
  induction e with
  | empty => intro j; simp [derivatives, Matches]; omega
  | symbols ranges =>
    intro j
    simp only [derivatives, Matches, next, Option.some.injEq]
    split
    · next h => simp [Matches, h]; omega
    · next h => simp [h]
  | anchor condition => intro j; simp [derivatives, Matches]; omega
  | sequence first second ih₁ ih₂ =>
    intro j
    simp only [derivatives, Matches, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨d, ⟨d', hd', rfl⟩ | hd, h⟩
      · obtain ⟨x, h₁, h₂⟩ := matches_andThen.1 h
        obtain ⟨lt, h₁⟩ := (ih₁ x).1 ⟨d', hd', h₁⟩
        exact ⟨Nat.lt_of_lt_of_le lt h₂.le, x, h₁, h₂⟩
      · split at hd
        · next empty =>
          obtain ⟨lt, h₂⟩ := (ih₂ j).1 ⟨d, hd, h⟩
          exact ⟨lt, i, (null first).1 empty, h₂⟩
        · cases hd
    · rintro ⟨lt, x, h₁, h₂⟩
      rcases Nat.lt_or_eq_of_le h₁.le with lt' | rfl
      · obtain ⟨d, hd, h⟩ := (ih₁ x).2 ⟨lt', h₁⟩
        exact ⟨_, .inl ⟨d, hd, rfl⟩, matches_andThen.2 ⟨x, h, h₂⟩⟩
      · obtain ⟨d, hd, h⟩ := (ih₂ j).2 ⟨lt, h₂⟩
        exact ⟨d, .inr (by rw [if_pos ((null first).2 h₁)]; exact hd), h⟩
  | choice first second ih₁ ih₂ =>
    intro j
    simp only [derivatives, Matches, List.mem_append, or_and_right, exists_or, ih₁, ih₂, and_or_left]
  | repeated body least most ih =>
    intro j
    simp only [derivatives]
    constructor
    · rintro ⟨d, hd, h⟩
      split at hd
      · next bounded =>
        obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
        obtain ⟨x, h₁, m, low, high, steps⟩ := matches_andThen.1 h
        obtain ⟨lt, h₁⟩ := (ih x).1 ⟨d', hd', h₁⟩
        have bound : ∀ n, most = some n → least ≤ n ∧ m + 1 ≤ n := by
          rintro n rfl
          have := high (n - 1) rfl
          simp at bounded
          omega
        refine ⟨Nat.lt_of_lt_of_le lt (steps.le fun _ _ h => h.le), ?_⟩
        have whole : Steps (Matches text body) (m + 1) i j := ⟨x, h₁, steps⟩
        split at low
        · next empty =>
          exact ⟨m + 1 + (least - (m + 1)), by omega, fun n hn => by have := bound n hn; omega, whole.pad ((null body).1 empty) _⟩
        · exact ⟨m + 1, by omega, fun n hn => (bound n hn).2, whole⟩
      · cases hd
    · rintro ⟨lt, k, low, high, steps⟩
      obtain ⟨m, x, hm, hx, h₁, rest, which⟩ := steps.firstMove (fun _ _ h => h.le) lt
      obtain ⟨d, hd, h⟩ := (ih x).2 ⟨hx, h₁⟩
      have bounded : (most.all fun n => decide (least ≤ n) && decide (0 < n)) = true := by
        cases most with
        | none => rfl
        | some n => have := high n rfl; simp; omega
      rw [if_pos bounded]
      refine ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, matches_andThen.2 ⟨x, h, m, ?_, ?_, rest⟩⟩
      · split
        · omega
        · next notEmpty =>
          rcases which with rfl | stay
          · omega
          · exact absurd ((null body).2 stay) notEmpty
      · intro n hn
        cases most with
        | none => cases hn
        | some n' => have := high n' rfl; simp at hn; omega

theorem search_iff (e : Regex) : ∀ (rest : List Nat) (i : Nat) (begun : List Regex), text.drop i = rest → i ≤ text.length →
    (search e (.of (before text i)) begun rest = true ↔
      (∃ d ∈ begun, ∃ j, Matches text d i j) ∨ ∃ i' j, i ≤ i' ∧ i' ≤ text.length ∧ Matches text e i' j)
  | [], i, begun, dropped, inside => by
    have last : i = text.length := by have := List.drop_eq_nil_iff.1 dropped; omega
    have past : text[i]? = none := by simp [last]
    have null := nullable_iff (text := text) i
    rw [past] at null
    simp only [search, List.any_eq_true, List.mem_cons]
    constructor
    · rintro ⟨d, rfl | hd, h⟩
      · exact .inr ⟨i, i, Nat.le_refl _, inside, (null _).1 h⟩
      · exact .inl ⟨d, hd, i, (null _).1 h⟩
    · rintro (⟨d, hd, j, h⟩ | ⟨i', j, h₁, h₂, h⟩)
      · cases h.atEnd past; exact ⟨d, .inr hd, (null _).2 h⟩
      · cases (by omega : i' = i); cases h.atEnd past; exact ⟨e, .inl rfl, (null _).2 h⟩
  | s :: rest, i, begun, dropped, inside => by
    have next : text[i]? = some s := by simpa using congrArg List.head? dropped
    have lt : i < text.length := (List.getElem?_eq_some_iff.1 next).1
    have null := nullable_iff (text := text) i
    rw [next] at null
    have later := search_iff e rest (i + 1) ((e :: begun).flatMap (derivatives (.of (before text i)) s)).eraseDups
      (by rw [← List.tail_drop, dropped]; rfl) lt
    rw [show before text (i + 1) = some s from next] at later
    simp only [search, Bool.or_eq_true, later, List.any_eq_true, List.mem_eraseDups, List.mem_flatMap, List.mem_cons]
    constructor
    · rintro (⟨d, rfl | hd, h⟩ | ⟨d', ⟨d, hd, hd'⟩, j, h⟩ | ⟨i', j, h₁, h₂, h⟩)
      · exact .inr ⟨i, i, Nat.le_refl _, inside, (null _).1 h⟩
      · exact .inl ⟨d, hd, i, (null _).1 h⟩
      · have h := ((derivatives_iff next d j).1 ⟨d', hd', h⟩).2
        rcases hd with rfl | hd
        · exact .inr ⟨i, j, Nat.le_refl _, inside, h⟩
        · exact .inl ⟨d, hd, j, h⟩
      · exact .inr ⟨i', j, by omega, h₂, h⟩
    · have here : ∀ d, (d = e ∨ d ∈ begun) → ∀ j, Matches text d i j →
          (∃ d, (d = e ∨ d ∈ begun) ∧ nullable (.of (before text i)) (.of (some s)) d = true) ∨
          ∃ d', (∃ d, (d = e ∨ d ∈ begun) ∧ d' ∈ derivatives (.of (before text i)) s d) ∧ ∃ j, Matches text d' (i + 1) j := by
        intro d hd j h
        rcases Nat.lt_or_eq_of_le h.le with lt' | rfl
        · obtain ⟨d', hd', h'⟩ := (derivatives_iff next d j).2 ⟨lt', h⟩
          exact .inr ⟨d', ⟨d, hd, hd'⟩, j, h'⟩
        · exact .inl ⟨d, hd, (null _).2 h⟩
      rintro (⟨d, hd, j, h⟩ | ⟨i', j, h₁, h₂, h⟩)
      · exact (here d (.inr hd) j h).imp_right .inl
      · rcases Nat.lt_or_eq_of_le h₁ with lt' | rfl
        · exact .inr (.inr ⟨i', j, lt', h₂, h⟩)
        · exact (here e (.inl rfl) j h).imp_right .inl

/-- **The search decides whether the expression occurs in the text.** -/
theorem occursIn_iff (e : Regex) (text : List Nat) : e.occursIn text = true ↔ e.OccursIn text := by
  have := search_iff (text := text) e text 0 [] rfl (Nat.zero_le _)
  simpa [occursIn, OccursIn, before, Neighbour.of] using this

end StatementLanguage.Regex
