-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The shown rows hide, pass the checks, and give what was sealed. -/
import Direct.HonestLedger
import Prover.Last
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Mind
variable [Setting] {L : Ledger} {w : Rows} {key : ℕ} {e : ℕ → F}
local notation "c" => Setting.parameters.cards

/-- A last oracle whose rows M are settled but for their random coefficients, and whose rows g are the cells under key. -/
structure LastRows (L : Ledger) (w : Rows) (key : ℕ) : Prop where
  word : w ∈ L.words w.id
  sizes : w.uniform = (c, 3 * c) ∧ w.narrow = false ∧ 3 * c ≤ w.rows ∧ 0 < c ∧ 0 < w.length ∧ w.length * w.rows < 2 ^ 64 ∧ key < 2 ^ 42
  first : ∀ i, ∀ row < c, L.Settled (w.load · [i, row])
  uniform : ∀ h i row, c ≤ row → row < 3 * c → w.load h [i, row] = h.tape (maskCell false key (w.length * row + i))
theorem LastRows.mono {L'} (a : LastRows L w key) (le : L ≤ L') : LastRows L' w key :=
  ⟨le.words _ _ a.word, a.sizes, fun i row m => (a.first i row m).mono le, a.uniform⟩
def shownCell (w : Rows) (key : ℕ) (l : List ℕ) : Cell := maskCell false key (w.length * (c * (1 + l[1]!) + l[0]!) + l[2]!)
theorem in_three {l : List ℕ} {a b d} (h : In l (tops [a, b, d])) (pa : 0 < a) (pb : 0 < b) (pd : 0 < d) :
    ∃ x < a, ∃ y < b, ∃ z < d, l = [x, y, z] := by
  obtain _ | ⟨u, _ | ⟨v, _ | ⟨k, ⟨⟩⟩⟩⟩ := h; dsimp only at u v k; exact ⟨_, by omega, _, by omega, _, by omega, rfl⟩
theorem uniform_row {card f} (a : card < c) (b : f < 2) : c ≤ c * (1 + f) + card ∧ c * (1 + f) + card < 3 * c := by
  interval_cases f <;> omega
variable (a : LastRows L w key)
include a
theorem LastRows.free (new : ∀ i, ¬L.barred (maskCell false key i)) : L.Free false [c, 2, w.length] (shownCell w key) := by
  obtain ⟨-, -, rows, pos, len, small, low⟩ := a.sizes
  refine ⟨fun l m l' m' eq => ?_, fun l m => ⟨new _, ?_, _, _, rfl⟩⟩ <;> obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := in_three m pos two_pos len
  · obtain ⟨x', hx', y', hy', z', hz', rfl⟩ := in_three m' pos two_pos len
    have : w.length * (c * (1 + y) + x) + z = w.length * (c * (1 + y') + x') + z' := congrArg (·.2.2) eq
    obtain ⟨u, rfl⟩ := (digit_eq hz hz').1 this
    obtain ⟨v, rfl⟩ := (digit_eq hx hx').1 u
    rw [Nat.add_left_cancel v]
  · have := (uniform_row hx hy).2
    refine ⟨show 2 * key + 2 < _ by omega, show w.length * (c * (1 + y) + x) + z < _ from lt_of_lt_of_le ?_ small.le⟩
    exact (Nat.add_lt_add_left hz _).trans_le (Nat.mul_le_mul_left _ (show _ + 1 ≤ _ by omega))
theorem LastRows.solve (h h') (same : L.Same h h') (eq : ∀ l, In l (tops [c, 2, w.length]) → shown e (w.value h) l = shown e (w.value h') l)
    (l) (m : In l (tops [c, 2, w.length])) : h.tape (shownCell w key l) = h'.tape (shownCell w key l) := by
  obtain ⟨u, -, rows, pos, len, -⟩ := a.sizes
  have eq := eq l m
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := in_three m pos two_pos len
  have row := uniform_row hx hy
  have g h : w.value h [z, c * (1 + y) + x] = h.tape (shownCell w key [x, y, z]) :=
    (clip_in _ (In.pair (by omega) (by omega))).trans ((if_neg fun k => by have := k.2; simp [Veil.covers, u] at this; omega).trans (a.uniform h z _ row.1 row.2))
  have M : w.value h [z, x] = w.value h' [z, x] := by
    unfold Rows.value; rw [clip_in _ (In.pair (by omega) (by omega)), clip_in _ (In.pair (by omega) (by omega))]
    split; swap; · exact a.first z x hx h h' same
    exact same.randomness _ w a.word x (by omega) ‹_ ∧ _›.2 (fun i _ _ _ e => e.resolve_right (by simp [a.sizes.2.1]) ▸ a.first i x hx h h' same) z ‹_ ∧ _›.1
  simpa [shown, g, M] using eq
omit a
theorem gap_unique {x y : Values} {m} (u : w.uniform = (c, 3 * c)) (pos : 0 < m) {S : ℕ → ℕ → ℕ → F}
    (agree : ∀ l, w.covers (l.getD 1 0) ∨ ¬In l (tops [m, w.rows]) → x l = y l)
    (hx : ∀ q < m, ∀ f < 2, ∀ card < c, S q f card - x [q, c * (1 + f) + card] - e f * x [q, card] = 0)
    (hy : ∀ q < m, ∀ f < 2, ∀ card < c, S q f card - y [q, c * (1 + f) + card] - e f * y [q, card] = 0) : x = y := funext fun l => by
  refine by_contra fun ne => ?_
  obtain ⟨row, inside⟩ := not_or.1 (mt (agree l) ne)
  obtain ⟨q, hq, r, -, rfl⟩ := (not_not.1 inside).two
  dsimp only at hq
  simp only [Veil.covers, u, List.getD_cons_succ, List.getD_cons_zero] at row
  obtain ⟨f, hf, card, hc, rfl⟩ : ∃ f < 2, ∃ card < c, r = c * (1 + f) + card :=
    if h : r < 2 * c then ⟨0, two_pos, r - c, by omega, by omega⟩ else ⟨1, one_lt_two, r - 2 * c, by omega, by omega⟩
  have a := hx q (by omega) f hf card hc; have b := hy q (by omega) f hf card hc
  rw [agree [q, card] (.inl (.inl (by simpa [u] using hc)))] at a
  exact ne (by linear_combination b - a)
theorem gap_zero {rows v : Values} {k len card f} {z : F} (hv : ∀ i < len, v [card, f, i] = shown e rows [card, f, i]) :
    ∑ i ∈ range (len - k), z ^ (k + i) * v [card, f, k + i] - pastF (rows [·, c * (1 + f) + card]) k len z - e f * pastF (rows [·, card]) k len z = 0 := by
  simp only [pastF, mul_sum, ← sum_sub_distrib]
  exact sum_eq_zero fun i m => by rw [hv _ (by have := mem_range.1 m; omega)]; simp [shown]; ring
theorem Rows.answers_last (plain : w.narrow = false) (h z) {q row} (a : q < w.points) (b : row < w.rows) :
    w.answers h z [q, row] = pastF (w.value h [·, row]) w.skip w.length (z [q]) := by
  rw [Rows.answers, plain, if_neg nofun, encoded, clip_in _ (In.pair (by omega) (by omega)), CodesKit.pastF_cut]; rfl
theorem Rows.word_at (plain : w.narrow = false) (h G) {q row} (a : q < w.n) (b : row < w.rows) :
    w.word h G [q, row] = pastF (w.value h [·, row]) 0 w.length (domLeaf G [q]) := by
  rw [Rows.word, plain, if_neg nofun, encoded, clip_in _ (In.pair (by omega) (by omega)), CodesKit.pastF_zero]; rfl
end Readable.Direct
