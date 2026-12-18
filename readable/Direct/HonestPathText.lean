-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a run of the text gives of the premises. -/
import Direct.HonestPath
import Direct.HonestLogic
import Direct.Played
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
variable [Setting] {last c : Script} {result : List ℕ} {ω : World} {t : Tree} {A : Aim}
/-- Numbers are distinct, oracles have veils, and listed arrays are nobody's own. -/
structure Script.Numbered (c : Script) : Prop where
  apart : c.nums.Nodup
  below : ∀ i ∈ c.nums, 2 ^ 25 ≤ i ∧ (i - 2 ^ 25) % 2 ^ 31 < c.counts.numbers
  veiled : ∀ id n rows rule, .commit id n rows rule ∈ c.loud → ∃ v, c.Covers id (.oracle v)
  data : ∀ q ∈ c.data, 2 ^ 25 ≤ q.1
theorem next_rank (b) (h : c.counts.numbers < 2 ^ 31) : (c.next b - 2 ^ 25) % 2 ^ 31 = c.counts.numbers := by
  unfold Script.next; rw [Nat.mod_eq_of_lt h]; split <;> omega
theorem Script.Numbered.add (a : c.Numbered) {d : Script} (b) (e : d.nums = c.nums ++ [c.next b]) (n : d.counts.numbers = c.counts.numbers + 1) (le : d.counts.numbers ≤ 2 ^ 31) :
    d.nums.Nodup ∧ ∀ i ∈ d.nums, 2 ^ 25 ≤ i ∧ (i - 2 ^ 25) % 2 ^ 31 < d.counts.numbers := by
  have r := next_rank (c := c) b (by omega)
  rw [e, n, List.forall_mem_append, List.forall_mem_singleton, r]
  exact ⟨List.nodup_append.2 ⟨a.1, List.nodup_singleton _, fun i u j v w => by cases List.mem_singleton.1 v; exact (w ▸ (a.2 i u).2).ne r⟩,
    fun i u => (a.2 i u).imp_right (·.trans (Nat.lt_succ_self _)), (next_range b).1, Nat.lt_succ_self _⟩
attribute [local simp] Script.loud Script.nums Script.emit Script.named Script.noted Script.cover Script.Covers Step.loud Step.num List.filter_cons List.filterMap_cons
theorem Plays.numbered (few : last.counts.numbers ≤ 2 ^ 31) (h : Plays last result c ω t) : c.counts.numbers ≤ 2 ^ 31 ∧ (c.Numbered → last.Numbered) := by
  induction h
  case accept => exact ⟨few, id⟩
  case send ih | commit ih | query ih =>
    refine ⟨Nat.le_of_succ_le (ih 0).1, fun a => have := a.add _ (by simp <;> rfl) rfl (ih 0).1; (ih 0).2 ⟨this.1, this.2, fun i n r u m => ?_, a.4⟩⟩
    have := a.3 i n r u; simp at m this ⊢; grind
  case made ih => exact ⟨Nat.le_of_succ_le ih.1, fun a => ih.2 { a with below := fun i u => (a.2 i u).imp_right Nat.lt_succ_of_lt }⟩
  case handOver ih => exact ⟨Nat.le_of_succ_le (ih 0).1, fun a => (ih 0).2 { a with below := fun i u => (a.2 i u).imp_right Nat.lt_succ_of_lt }⟩
  case list ih => exact ih.imp_right fun u a => u { a with data := by simpa [or_imp, forall_and, listedNumber] using ⟨by simpa using a.4, by omega⟩ }
  case index ih => exact (ih 0 0).imp_right fun u a => u ⟨.nil, nofun, nofun, a.4⟩
  case define ih | ghost ih | draw ih => exact ih.imp_right fun u a => u ⟨by simpa using a.1, by simpa [Counts.after] using a.2, by simpa using a.3, a.4⟩
  case pick ih => exact (ih 0).imp_right fun u a => u ⟨by simpa using a.1, by simpa [Counts.after] using a.2, by simpa using a.3, a.4⟩
  case reveal ih | strings ih | listed ih | drawn ih => exact (ih 0).imp_right fun u a => u { a with }
  all_goals rename_i ih; exact ih.imp_right fun u a => u { a with }
/-- What is left are the sealed arrays, which must be revealed, and the notes. -/
theorem Plays.foreseen {P : Play} {f inputs first} (h : Plays last result c ω t) (empty : c.steps = #[] ∧ c.covers = #[] ∧ c.data = #[]) (few : last.counts.numbers ≤ 2 ^ 31)
    (formed : P.Formed) (R : RendersText P last f inputs first) (solved : ∀ id, (id, .solved) ∈ P.covers → id ∈ last.revealed)
    (shown : ∀ o v, (o, .oracle v) ∈ P.covers → v.uniform.1 < v.uniform.2 → (∀ id z, (id, .answers o z) ∈ P.covers → id ∈ last.revealed) ∧
      ∀ id M s i r, .query id o M s i r ∈ P.moves → id ∈ last.revealed)
    (noted : ∀ l ∈ last.notes.toList, A.noted l) (future : ∀ key, ∀ l ∈ last.foretold key, Setting.future key = l)
    (start : (∀ i ∈ Setting.shown, ¬Brought i) ∧ ∀ n rows, (indexWord, n, rows) ∉ Setting.words) : Foreseen A last := by
  have N := (h.numbered few).2 (by constructor <;> simp [empty])
  have keyed := h.grows.keyed (by simp [Script.Keyed, empty])
  have up {id v} (u : last.Covers id v) : (id, v) ∈ P.covers := R.covers ▸ List.mem_append_right _ u
  have all {o} {p : Prop} (u : ∀ v, last.Covers o (.oracle v) → v.uniform.1 < v.uniform.2 → p) : p ∨ ∀ r, last.veils o r :=
    (em _).imp_right fun n r v m => by have := mt (u v m) n; unfold Veil.covers; omega
  refine ⟨⟨N.1, fun id n rows rule v m u => ?_, fun id u => solved id (up u), fun id o z u => all fun v m lt => (shown o v (up m) lt).1 id z (up u), fun id o z u => ?_,
    fun id o M s i r u => all fun v m lt => (shown o v (up m) lt).2 _ _ _ _ _ (R.query _ _ _ _ _ _ u ?_), fun q u => not_brought (by have := N.4 q u; omega)⟩, keyed, noted, future, start⟩
  · obtain ⟨_, _, m', a, b, d, -⟩ := (formed.covers _ (up u)).2
    obtain ⟨_, m'⟩ := R.commit _ _ _ m'; cases one_step N.1 m m' rfl rfl; exact ⟨a, b, d⟩
  · obtain ⟨s, m, e⟩ := covered_step keyed u
    cases s <;> cases e; · exact ⟨_, m⟩
    obtain ⟨_, v⟩ := N.3 _ _ _ _ m; cases one_cover N.1 keyed u v
  · rintro rfl; obtain ⟨s, a, e⟩ := covered_step keyed m
    exact absurd (N.2 _ (List.mem_filterMap.2 ⟨s, a, said_num e⟩)).1 (by decide)
/-- A twin that ends closed has an honest tree. -/
theorem honest_tree {β} {v : V β} {L out} (h : hp A v .start L fun _ _ L' => L'.Closed) : (v.tree out).Honest A L := h _ fun _ _ _ => id
end Readable.Direct
