-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryShort.lean: on the first chunk the function of every length is that of KL/Ten. -/
import KL.EveryFlat
import KL.SpecLimits
import KL.SpecTotal
namespace KL.Every
open Finset Spec Ints Ten
/-- The first warmth is 1. -/
def _root_.KL.Ten.Settings.even (S : Settings) : Bool := ∀ G ∈ S.longer, G.warmth.getD 0 0 = 2 ^ G.bits ∧ ∀ i < S.layers.size, (S.block (i + 1)).rotary ∨ 0 < (S.block (i + 1)).q.shift
/-- So many rows lie in the first chunk. -/
def _root_.KL.Ten.Settings.early (S : Settings) (rows : ℕ) : Prop := ∀ G ∈ S.longer, rows + G.offset ≤ G.chunk
/-- At offset 1 a chunk's last row takes the next warmth. -/
def _root_.KL.Ten.Settings.closes (S : Settings) : ℕ := S.longer.elim 0 fun G => if G.offset = 1 then G.chunk else 0
/-- The rows that requests use, out of the given number of rows. -/
def _root_.KL.Ten.Settings.used (S : Settings) (rows : ℕ) : ℕ := if S.closes = rows then rows - 1 else rows
instance (S : Settings) (rows) : Decidable (S.early rows) := by unfold Settings.early; infer_instance
theorem _root_.KL.Ten.Settings.early.mono {S : Settings} {a b} (h : S.early a) (k : b ≤ a) : S.early b := fun G m => (Nat.add_le_add_right k _).trans (h G m)

theorem round_up {x : ℤ} {k} (h : 0 < k) (b) : round (2 ^ b * x) (k + b) = round x k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Ints.round, Ints.round, show 0 + k + 1 + b - 1 = b + (0 + k + 1 - 1) by omega, add_comm _ b, pow_add, pow_add, ← mul_add, Int.mul_ediv_mul_of_pos _ _ (by positivity)]
theorem first_congr {f g : ℕ → ℤ} : ∀ {n}, (∀ k ≤ n, f k = g k) → first f n = first g n ∧ first g n ≤ n
  | 0, _ => ⟨rfl, le_rfl⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := first_congr (n := n) fun k m => h k (by omega)
    simp only [first, a, h _ (b.trans n.le_succ), h _ le_rfl, true_and]; split <;> omega
theorem largest_congr {f g : ℕ → ℤ} {n} (h : ∀ k ≤ n, f k = g k) : largest f n = largest g n := by rw [largest, (first_congr h).1, h _ (first_congr h).2, largest]
variable {A : Soft} {J : Join} {n t : ℕ} {scale : ℤ} {s s' v v' : ℕ → ℤ}
theorem attend_congr (hs : ∀ r ≤ t, s r = s' r) (hv : ∀ r ≤ t, v r = v' r) : A.attend scale s v t = A.attend scale s' v' t := by
  have k (x y : ℕ → ℤ) (h : ∀ r ≤ t, x r = y r) : ∑ r ∈ range (t + 1), A.weight (largest s t - s r) * x r = ∑ r ∈ range (t + 1), A.weight (largest s' t - s' r) * y r :=
    sum_congr rfl fun r m => by rw [largest_congr hs, hs r (Nat.le_of_lt_succ (mem_range.1 m)), h r (Nat.le_of_lt_succ (mem_range.1 m))]
  have := k 1 1 fun _ _ => rfl
  simp only [Pi.one_apply, mul_one] at this
  simp only [Soft.attend, this, k v v' hv]
theorem inside_first (h : t < n) : inside A n t scale s v = A.attend scale s v t := by simp [inside, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
theorem across_first (h : t < n) (one : J.weight 0 = 2 ^ J.live) (p : 0 < A.shift) : across A J n t scale s v = A.attend scale s v t := by
  have o : 0 < A.octave := by unfold Soft.octave; cases A.cells <;> simp
  have u : upTo n t 0 = t := by simp only [upTo]; omega
  have d : drop A n t s 0 = 0 := by simp only [drop, top, u, mul_zero, zero_add, sub_self, zero_sub]; exact Int.toNat_eq_zero.2 (Int.ediv_neg_of_neg_of_pos (by omega) o).le
  have j (x) : joined A J n t s x = 2 ^ J.live * ∑ r ∈ range (t + 1), A.weight (largest s t - s r) * x r := by simp [joined, Nat.div_eq_of_lt h, part, level, d, u, one]
  simp only [across, j, more, if_pos h, add_zero, mul_one, Soft.attend]
  generalize ∑ r ∈ range (t + 1), A.weight (largest s t - s r) = T
  rw [show 2 * (scale * 2 ^ J.live) + A.near * (2 ^ J.live * T) = 2 ^ J.live * (2 * scale + A.near * T) by ring, mul_left_comm 2, Int.mul_ediv_mul_of_pos _ _ (by positivity), mul_left_comm, round_up p]
variable {S : Settings} {G : Longer} {L : Block} {w : Layer} {X X' : ℕ → Row}
theorem middle_first (warm : G.warmth.getD 0 0 = 2 ^ G.bits) (hL : L.rotary ∨ 0 < L.q.shift) (ht : t + G.offset < G.chunk) (h : ∀ r ≤ t, X r = X' r) :
    middle S G L J w X t = Ten.middle S L w X' t := by
  have lt : t < G.chunk := by omega
  have sm {key r l} (m : r ≤ t) : sums S w X key r l = sums S w X' key r l := by simp only [sums, h r m]
  have q {g k p c} : query S G L w X t g k p c = Ten.query S L w X' t g k p c := by
    simp only [query, Ten.query, sm le_rfl, Nat.mod_eq_of_lt lt]; split; · rfl
    rw [Longer.warm, Nat.div_eq_of_lt ht, warm, mul_left_comm, round_up (hL.resolve_left ‹_›), rotated, if_neg ‹_›]
  have sc {g k} (r) (m : r ≤ t) : score S G L w X t g k r = Ten.score S L w X' t g k r := by
    simp only [score, Ten.score, q, key, Ten.key, opened, sm m, Nat.mod_eq_of_lt (m.trans_lt lt)]
  have vl {k p c} (r) (m : r ≤ t) : value S L w X r k p c = value S L w X' r k p c := by simp only [value, valueSum, opened, sm m, h r m]
  have a {g k p c} : attended S G L J w X t g k p c = L.soft.attend (L.scale.getD (Dims.heads * g + k) 0) (Ten.score S L w X' t g k) (value S L w X' · k p c) t := by
    rw [← attend_congr sc vl, attended, if_pos lt, inside_first lt]
  funext c; simp only [middle, Ten.middle, a, h t le_rfl]
variable {T : Tensors} {u : ℕ → ℕ → ℤ} {i : ℕ}
/-- **On the first chunk the two functions agree.** -/
theorem firstChunk (even : S.even) (hi : i ≤ S.layers.size) (ht : S.early (t + 1)) : stream S T u i t = Ten.stream S T u i t := by
  unfold stream; cases e : S.longer with
  | none => rfl
  | some G =>
    obtain ⟨warm, all⟩ := of_decide_eq_true even G e; replace ht := ht G e
    show chunked S G T u i t = _
    induction i generalizing t with
    | zero => rfl
    | succ i ih =>
      rw [chunked, Ten.stream, middle_first warm (all i hi) (by omega) fun r m => ih (by omega) (by omega)]
/-- KL/Ten doesn't read the further settings. -/
theorem unread (G) : Ten.stream { S with longer := G } T u = Ten.stream S T u := by
  funext i; induction i with
  | zero => rfl
  | succ i ih => funext t; rw [Ten.stream, Ten.stream, ih]; rfl
theorem flat_first (even : S.even) (ht : S.early (t + 1)) : (flat S).out T u t = (Ten.body S).out T u t ∧
    ∀ i < S.layers.size + 1, (flat S).probed T u i t = (Ten.body S).probed T u i t ∧ (flat S).capped T u i t = (Ten.body S).capped T u i t :=
  ⟨by simp only [flat, Ten.body, firstChunk even le_rfl ht], fun i m => by simp only [flat, Ten.body, firstChunk even (Nat.le_of_lt_succ m) ht, firstChunk even (i := i - 1) (by omega) ht, and_self]⟩
theorem flat_none (h : S.longer = none) : flat S = Ten.body S := by simp only [flat, stream, h, Option.elim]; rfl
variable {B : Batch}
theorem within {L a s} (h : B.admits L) (ht : t < 32 * B.spans) : t - B.start L a s t < 32 * B.longest := by
  have := h a s (t / 32) (by omega); have := @Batch.longest_is B
  simp only [least, Reach.spans, Reach.long, cond_false, Batch.start] at *; split_ifs at * <;> omega
theorem packs (even : S.even) (few : S.early (32 * B.longest)) (h : (Ten.body S).Packs B) : (flat S).Packs B := ⟨h.format, h.one, fun L W u e n a b c d f g k => by
  intro t o v ht; have x := h.forces L W u e n a b c d f g k ht; have y := flat_first (T := W.weights) (u := v) (t := t - o) even (few.mono (within a (ht.trans_le g)))
  rw [y.1]; exact ⟨x.1, fun c m i hi => by rw [(y.2 i hi).1, (y.2 i hi).2]; exact x.2 c m i hi⟩⟩
theorem packsTotal {H} (even : S.even) (few : S.early (32 * B.longest)) (h : (Ten.body S).PacksTotal H B) : (flat S).PacksTotal H B := ⟨h.format, h.once, h.batch, fun w u t a b c => by
  rw [(flat_first even (few.mono c)).1]; exact h.short w u t a b c⟩
theorem flat_told {X : Limits} (h : X.Told (Ten.body S) B) : X.Told (flat S) B := h
end KL.Every
