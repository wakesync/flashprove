-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysHalved.lean: the marks of ten bits' clamps count just the clamps that halve a number. -/
import KL.SaysInts
import KL.TenClamped
import KL.TenTotal
import KL.EvenTerm
namespace KL.Ten
open Finset Spec Ints
open Says.Ints (halved)
variable {y : ℤ} {low top n : ℕ} {S : Settings}
theorem halved_iff {u} : halved y low top u ↔ 2 ^ (top - 1) ≤ |taken y low top| ∧ (u ∨ taken y low top ≠ -2 ^ (top - 1)) := by
  rw [halved, show (y - clamp y low top) / 2 ^ low = taken y low top from Int.ediv_eq_of_eq_mul_right (two_pow_pos _).ne' (by rw [clamp, taken, held']; linear_combination -Int.mul_ediv_add_emod y (2 ^ low)), decide_eq_true_eq]
theorem differing_iff (k : 0 < top) (h : -2 ^ n ≤ y / 2 ^ low ∧ y / 2 ^ low - (2 ^ top - 1) < 2 ^ n) : differing top n (taken y low top) ≠ 0 ↔ halved y low top := by
  have r : -2 ^ n ≤ taken y low top ∧ taken y low top < 2 ^ n := by have := two_pow_pos top; have := two_pow_pos n; rw [taken, held']; omega
  rw [halved_iff, le_abs]; generalize taken y low top = E at *; have := two_pow_pos (top - 1)
  by_cases c : top ≤ n + 1; · rw [ne_eq, differing_zero ⟨k, c⟩ r]; simp only [Bool.false_eq_true, false_or]; omega
  have : (2 : ℤ) ^ n < 2 ^ (top - 1) := pow_lt_pow_right₀ one_lt_two (by omega)
  rw [differing, show n + 1 - top = 0 by omega, sum_range_zero]; simp only [Bool.false_eq_true, false_or]; omega
def Norm.Halved [Dims] (N : Norm) (b : ℕ) (V : ℕ → ℤ) : Prop := ∃ c < Dims.width, halved (N.raised b V c) (b - N.less - N.top) N.top N.unsigned
theorem Norm.count_iff [Dims] {N : Norm} {b V c} (ok : N.ok b) (h : N.ample b) (hc : c < Dims.width) : N.count b V c ≠ 0 ↔ halved (N.raised b V c) (b - N.less - N.top) N.top N.unsigned := by
  have r := raised_range (V := V) ok h hc; have k : 2 ≤ N.top := by have := of_decide_eq_true ok; omega
  rw [count, ← product, ← raised]; unfold takes at r; generalize N.raised b V c = y, b - N.less - N.top = low at *
  cases u : N.unsigned <;> simp only [u, if_true, Bool.false_eq_true, if_false] at r ⊢; exact differing_iff (by omega) r
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_lt (show 0 < N.top by omega); have p := two_pow_pos j; have := two_pow_pos (N.excess + 1)
  rw [halved_iff, show N.excess + 2 - N.top = N.excess + 1 - (N.top - 1) by omega]; simp only [e, zero_add, Nat.add_sub_cancel, true_or, and_true] at r ⊢
  have d : bit (held' y low (j + 1)) j = if held' y low (j + 1) < 2 ^ j then 0 else 1 := by
    have : 0 ≤ held' y low (j + 1) ∧ held' y low (j + 1) < 2 * 2 ^ j := by rw [held', pow_succ]; omega
    rw [bit]; split; exacts [by rw [Int.ediv_eq_zero_of_lt this.1 ‹_›]; rfl, by rw [(Int.ediv_eq_iff_of_pos p).2 (show 1 * _ ≤ _ ∧ _ by omega)]; rfl]
  have x : let X := taken y low (j + 1) + (2 ^ (N.excess + 1) - 1) * (1 - bit (held' y low (j + 1)) j); 0 ≤ X ∧ X < 2 ^ (N.excess + 1) ∧ |taken y low (j + 1)| < 2 ^ (N.excess + 1) := by
    rw [d, abs_lt, taken, held']; rw [pow_succ _ j] at r ⊢; split <;> omega
  by_cases c : j ≤ N.excess + 1; · rw [ne_eq, unsigned_zero c ⟨x.1, x.2.1⟩ (by rw [d]; split <;> simp), add_sub_cancel_right, not_lt]
  have : (2 : ℤ) ^ (N.excess + 1) ≤ 2 ^ j := two_pow_le (by omega)
  rw [show N.excess + 1 - j = 0 by omega, sum_range_zero]; omega
def Value.halves (v : Value) (x : ℤ) : Bool := halved (round x v.shift + 2 ^ (v.bits - 1)) (v.bits - v.top) v.top
theorem Value.count_iff {v : Value} {x R} (k : 0 < v.top) (h : v.suits R) (hx : |x| ≤ R) : v.count x ≠ 0 ↔ v.halves x := by
  have m {x y : ℤ} (h : x ≤ y) : (round x v.shift + 2 ^ (v.bits - 1)) / 2 ^ (v.bits - v.top) ≤ (round y v.shift + 2 ^ (v.bits - 1)) / 2 ^ (v.bits - v.top) :=
    Int.ediv_le_ediv (two_pow_pos _) (add_le_add_left (Int.ediv_le_ediv (two_pow_pos _) (add_le_add_left h _)) _)
  exact differing_iff k (by have := m (abs_le.1 hx).1; have := m (abs_le.1 hx).2; have := of_decide_eq_true h; omega)
theorem channels_onto [Dims] {c} (h : c < Dims.width) : ∃ e, Ok e ∧ (radix (channels ++ [lane])).val e = c :=
  (Even.exists_radix (.of_map (·.name) (by simp [channels, thirds, lane])) c (h.trans_eq channels_volume.symm) _ ok_zero).imp fun _ k => ⟨k.1, k.2.1⟩
theorem entries_onto [Dims] {n x} (h : n < Dims.heads) (k : x < 128) : ∃ e, Ok e ∧ (radix (entries.take 3)).val e = n ∧ e Llama.pA = x / 64 ∧ (radix [⟨1, 129⟩, lane]).val e = x % 64 := by
  obtain ⟨d, o, r, -⟩ := Even.exists_radix (vs := [Llama.pA, ⟨1, 129⟩, lane]) (by decide) x k _ ok_zero
  obtain ⟨e, p, s, u⟩ := Even.exists_radix (vs := thirds Dims.heads 126) (.of_map (·.name) (by simp [thirds])) n (h.trans_eq (thirds_volume (by omega)).symm) _ o
  have a (v : Var) (m : v.name ∉ [126, 127, 128]) := u v fun y => m (List.mem_map_of_mem (f := (·.name)) y)
  have := o ⟨1, 129⟩; have : d lane ≤ 31 := o _
  replace r : 64 * d Llama.pA + (32 * d ⟨1, 129⟩ + (1 * d lane + 0)) = x := by simp only [val_radix_cons, val_radix_nil] at r; exact r
  refine ⟨e, p, s, by rw [a _ (by decide)]; simp only at *; omega, ?_⟩
  simp only [val_radix_cons, val_radix_nil, a ⟨1, 129⟩ (by decide), a lane (by decide)]; show 32 * _ + (1 * _ + 0) = _; simp only at *; omega
/-- In layer i + 1: its first norm, v, its second norm, and the last norm in the last layer. -/
def Marked (S : Settings) (w : Tensors) (u : ℕ → ℕ → ℤ) (t i : ℕ) : Prop := let L := S.block (i + 1); let X := stream S w u i; let outer i := (S.outer i).Halved (S.code.bits + 3) (last S w u i t)
  (outer i ∨ ∃ n < Dims.heads, ∃ e < 128, L.v.halves (valueSum S L (w (i + 1)) X t [n, e / 64, e % 64])) ∨ L.inner.Halved (L.code.bits + 3) (middle S L (w (i + 1)) X t) ∨ i = S.layers.size - 1 ∧ outer (i + 1)
def Settings.marking (S : Settings) : Bool := S.full && (0 < S.layers.size ∧ ∀ i < S.layers.size, 0 < (S.block (i + 1)).v.top)
theorem marks_iff (ok : S.ok) (h : S.marking) {w} (F : (body S).Format w) {ticks word} (all : ∀ q ∈ sites S, word q < ticks ∧ (site S q.1 q.2).digits.Nodup) (u t) :
    (∃ k < ticks, (limitsBy S ticks word).held w u k t ≠ 0) ↔ ∃ i < S.layers.size, Marked S w u t i := by
  obtain ⟨full, h⟩ := Bool.and_eq_true_iff.1 h; replace h := of_decide_eq_true h
  have norm {N : Norm} {b V x y} (ok : N.ok b) (h : N.ample b) : (∃ e, Ok e ∧ N.count b V ((vals e (onChannels x y).ixs).headD 0) ≠ 0) ↔ N.Halved b V :=
    ⟨fun ⟨e, o, k⟩ => ⟨_, channels_lt o, (Norm.count_iff ok h (channels_lt o)).1 k⟩,
      fun ⟨c, m, k⟩ => let ⟨e, o, r⟩ := channels_onto m; ⟨e, o, by subst r; exact (Norm.count_iff ok h m).2 k⟩⟩
  have fit : S.fits := by rw [Settings.full, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at full; exact full.1.2.1
  have shut (i) (hi : i ≤ S.layers.size) := (rows ok full fit F i hi).imp fun _ k => of_decide_eq_true (of_decide_eq_true k.1).1
  have outer (i) (hi : i ≤ S.layers.size) : (∃ e, Ok e ∧ counts S i w u 0 t (vals e (site S i 0).ixs) ≠ 0) ↔ (S.outer i).Halved (S.code.bits + 3) (last S w u i t) :=
    (shut i hi).elim fun _ k => by cases i <;> exact norm (S.outer_ok ok hi) k.1
  have rest (i) (hi : i < S.layers.size) : let L := S.block (i + 1); let X := stream S w u i
      ((∃ e, Ok e ∧ counts S (i + 1) w u 1 t (vals e (site S (i + 1) 1).ixs) ≠ 0) ↔ ∃ n < Dims.heads, ∃ e < 128, L.v.halves (valueSum S L (w (i + 1)) X t [n, e / 64, e % 64])) ∧
      ((∃ e, Ok e ∧ counts S (i + 1) w u 2 t (vals e (site S (i + 1) 2).ixs) ≠ 0) ↔ L.inner.Halved (L.code.bits + 3) (middle S L (w (i + 1)) X t)) := by
    obtain ⟨Z, K⟩ := sound ok full fit F hi; obtain ⟨_, k⟩ := shut i hi.le; have f := of_decide_eq_true K.fits
    refine ⟨?_, norm (of_decide_eq_true K.ok).2.1.1 (of_decide_eq_true f.2.2.1).1⟩
    have l := Norm.lengths (V := last S w u i t) K.before k.2.2.2
    have G : Good S (S.outer i) (stream S w u i t) := stream_eq .. ▸ ⟨l.1, l.2, by
      have := of_decide_eq_true K.before; have := mul_nonneg (show 0 ≤ (S.outer i).gain by omega) (Norm.length_pos (N := S.outer i) (V := last S w u i t)).le; have := two_pow_pos (24 - (S.outer i).lower)
      simp only [Norm.row, Ints.round, abs_le]; omega⟩
    have v {n p c} (a : n < Dims.heads) (b : p < 2) (d : c < 64) := Value.count_iff (h.2 i hi) f.1.2.2.2.2.2.1 (K.sums (g := 0) G Dims.sizes.2.1.1 a b d).2.2
    have ix (e) : vals e (site S (i + 1) 1).ixs = [(radix (entries.take 3)).val e, e Llama.pA, (radix [⟨1, 129⟩, lane]).val e] := by simp [site, onEntries, Tally.ixs, Ix.val_on]
    simp only [ix]
    refine ⟨fun ⟨e, o, z⟩ => ?_, fun ⟨n, a, x, b, z⟩ => ?_⟩
    · have p : e Llama.pA ≤ 1 := o _; have c : (radix [⟨1, 129⟩, lane]).val e < 64 := radix_lt o _
      exact ⟨_, entries_lt o, 64 * e Llama.pA + (radix [⟨1, 129⟩, lane]).val e, by omega, by rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; exact (v (entries_lt o) (by omega) c).1 z⟩
    obtain ⟨e, o, r⟩ := entries_onto a b
    refine ⟨e, o, ?_⟩
    rw [r.1, r.2.1, r.2.2]
    exact (v a (by omega) (by omega)).2 z
  rw [clamped_iff all]; simp only [sites, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, rfl | ⟨i, hi, rfl | rfl | rfl⟩, z⟩
    exacts [⟨0, h.1, .inl (.inl ((outer 0 h.1.le).1 z))⟩, if c : i = S.layers.size - 1 then ⟨i, hi, .inr (.inr ⟨c, (outer _ hi).1 z⟩)⟩ else ⟨i + 1, by omega, .inl (.inl ((outer _ hi).1 z))⟩,
      ⟨i, hi, .inl (.inr ((rest i hi).1.1 z))⟩, ⟨i, hi, .inr (.inl ((rest i hi).2.1 z))⟩]
  rintro ⟨i, hi, (z | z) | z | ⟨-, z⟩⟩
  exacts [⟨(i, 0), by cases i; exacts [.inl rfl, .inr ⟨_, by omega, .inl rfl⟩], (outer i hi.le).2 z⟩, ⟨_, .inr ⟨i, hi, .inr (.inl rfl)⟩, (rest i hi).1.2 z⟩, ⟨_, .inr ⟨i, hi, .inr (.inr rfl)⟩, (rest i hi).2.2 z⟩, ⟨_, .inr ⟨i, hi, .inl rfl⟩, (outer _ hi).2 z⟩]
end KL.Ten
