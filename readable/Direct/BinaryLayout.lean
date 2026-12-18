-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a card's message under a binary root holds: the words of tables and folded rows, and eq at their addresses. -/
import Protocol.ForProofs.RootLayout
import KL.BinOpen
noncomputable section
namespace Readable
open KL KL.RulesKit Finset
theorem weight_split {n l : ℕ} (r : List E) (h : ℕ) (lt : l < 2 ^ n) : weight r (2 ^ n * h + l) = weight (r.take n) l * weight (r.drop n) h := by
  induction n generalizing r l with
  | zero => obtain rfl : l = 0 := by omega
            simp [weight]
  | succ n ih => cases r with
    | nil => simp [weight]
    | cons c r =>
      rw [pow_succ', mul_assoc] at *
      simp only [List.take_succ_cons, List.drop_succ_cons, weight, Nat.mul_add_mod]
      rw [Nat.mul_add_div two_pos, ih r (by omega), mul_assoc]
theorem under_ceilDiv {a b s : ℕ} (h : 0 < b) : s < ceilDiv a b ↔ b * s < a := by
  rw [ceilDiv, Nat.lt_div_iff_mul_lt h, mul_comm]; omega
theorem le_two_pow (n) : n ≤ 2 ^ log2 n := Nat.le_pow_clog one_lt_two n

variable (L : RootLayout) (M : ℕ → E)
/-- The word at an address of the stream, from the message M by address 64 column + row. -/
def RootLayout.streamed (a : ℕ) : E :=
  ((L.parts.zip L.firsts).map fun q => if q.2 ≤ a ∧ a < q.2 + 64 * q.1.2 then M (64 * q.1.1 + (a - q.2)) else 0).sum
def WordBlock.number (b : WordBlock) (j1 m run : ℕ) : ℕ := b.many * (b.slices * j1 + m) + run
def WordBlock.at (b : WordBlock) (j1 m run i k : ℕ) : ℕ := b.address + (2 ^ (b.size + b.width) * b.number j1 m run + (2 ^ b.width * i + k))
def WordBlock.word (b : WordBlock) (S : ℕ → E) (j1 a word : ℕ) : E :=
  ∑ run ∈ range b.many, ∑ i ∈ range (2 ^ b.size), ∑ m ∈ range b.slices, ∑ k ∈ range (2 ^ b.width),
    if a = b.a + 2 ^ b.size * run + i ∧ b.first + 2 ^ b.width * m + k = word then S (b.at j1 m run i k) else 0
/-- A table's word at the long place (j1, a). -/
def RootLayout.word (t : Hashed) (j1 a word : ℕ) : E :=
  (L.blocks.map fun b => if b.table = t then b.word (L.streamed M) j1 a word else 0).sum
/-- Element i of a folded row. -/
def islandAt (q : ℕ × ℕ) (i : ℕ) : E := M (64 * q.1 + i) + Bin.y * M (64 * q.2 + i)

/-- Runs are aligned, and whole columns of 64 words aren't cut. -/
def WordBlock.Whole (b : WordBlock) : Prop :=
  2 ^ b.size ∣ b.a ∧ (128 ∣ b.table.J2 * b.table.rows → b.first = 0 ∧ b.width = 6 ∧ 128 * b.slices = b.table.J2 * b.table.rows)
theorem whole_blocks {tables narrow} : ∀ b ∈ wordStream tables narrow, b.Whole := fun _ m => by
  rw [wordStream, ← List.map_uncurry_zip_eq_zipWith] at m
  obtain ⟨⟨b, _⟩, z, rfl⟩ := List.mem_map.1 m; clear m
  obtain ⟨t, -, m⟩ := List.mem_flatMap.1 ((List.perm_insertionSort ..).subset (List.of_mem_zip z).1)
  obtain ⟨q, u, y⟩ := List.mem_flatMap.1 (List.mem_of_mem_filter m)
  obtain ⟨r, v, rfl⟩ := List.mem_map.1 y; clear m y z
  refine ⟨?_, fun ⟨n, (e : t.J2 * t.rows = _)⟩ => show q.1 = 0 ∧ q.2.2 = 6 ∧ 128 * q.2.1 = t.J2 * t.rows from ?_⟩
  · obtain v | v := List.mem_append.1 v
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 v; exact (pow_dvd_pow 2 i.le_succ).mul_left _
    · cases List.mem_singleton.1 v; exact dvd_zero _
  generalize x : List.argmin (β := ℕ) _ _ = o at u
  have none : [] ∈ _ := List.mem_filter (p := fun l : List ℕ => l.length ≤ narrow && t.J2 * t.rows / 2 % 64 ≤ (l.map (2 ^ ·)).sum)
    (as := (List.range' 1 6).reverse.sublists).2 ⟨by simp, by simp; omega⟩
  obtain _ | l := o; · exact absurd (List.argmin_eq_none.1 x) (List.ne_nil_of_mem none)
  obtain rfl : l = [] := by simpa using (by simpa using List.le_of_mem_argmin none x : _ ∧ _).2
  cases List.mem_singleton.1 u; exact ⟨rfl, rfl, by dsimp only; omega⟩
structure RootLayout.Fits (tails : ℕ) (tables : List Hashed) (folded : List ℕ) : Prop where
  parts : ∀ q ∈ L.parts.zip L.firsts, L.unit ∣ q.2 ∧ L.unit ∣ 64 * q.1.1 ∧ (L.unit ∣ 64 * q.1.2 ∨ q.2 + 64 * q.1.2 = L.firsts.getLast!)
  blocks : ∀ b ∈ L.blocks, b.table ∈ tables ∧ b.a + 2 ^ b.size * b.many ≤ b.table.A ∧ 2 ^ (b.size + b.width) ∣ b.address ∧
    b.address + b.words ≤ L.firsts.getLast! ∧ b.size + b.width ≤ log2 L.unit ∧ L.unit = 2 ^ log2 L.unit ∧ log2 L.unit ≤ 6 + log2 L.length
  islands : ∀ q ∈ L.islands.zip folded, 0 < q.2 ∧ 64 ∣ q.2 ∧ q.1.1 ≤ q.1.2 ∧ 2 ^ log2 q.2 ∣ 64 * q.1.1 ∧ 2 ^ log2 q.2 ∣ 64 * q.1.2
  count : L.islands.length = folded.length
  inside : ∀ room ∈ L.rooms folded, tails ≤ room.1 ∧ room.1 + room.2 ≤ L.length
  apart : (L.rooms folded).Pairwise fun a b => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1
  whole : ∀ b ∈ L.blocks, b.Whole
variable {L} {tails tables folded}
theorem RootLayout.Fits.of {n} (h : (layOut tails n tables folded).fits tails tables folded) : (layOut tails n tables folded).Fits tails tables folded :=
  let ⟨a, b, c, d, e, f⟩ := of_decide_eq_true h; ⟨a, b, c, d, e, f, whole_blocks⟩
namespace RootLayout.Fits
variable (ok : L.Fits tails tables folded)
include ok
theorem part_in {q} (m : q ∈ L.parts.zip L.firsts) : q.1.1 + q.1.2 ≤ L.length := (ok.inside _ (List.mem_append_left _ (List.of_mem_zip m).1)).2
theorem island_in {q} (m : q ∈ L.islands.zip folded) : 64 * q.1.2 + q.2 ≤ 64 * L.length := by
  have := (ok.inside (q.1.2, q.2 / 64) (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, m, by simp⟩))).2
  have := (ok.islands q m).2.1
  dsimp only at *; omega
theorem on_unit {r : List E} (len : r.length = 6 + log2 L.length) {k u l} (pow : L.unit = 2 ^ k) (le : k ≤ r.length) (lt : l < 2 ^ k)
    (inside : 2 ^ k * u + l < L.firsts.getLast!) {high : ℕ → E} (eq : ∀ i < 2 ^ (r.drop k).length, high i = weight (r.drop k) i) :
    L.streamed (weight r) (2 ^ k * u + l) = weight (r.take k) l * (L.parts.zipWith (fun q first =>
      ∑ s ∈ range (ceilDiv (64 * q.2) L.unit), (if u = first / L.unit + s then 1 else 0) * high (64 * q.1 / L.unit + s)) L.firsts).sum := by
  rw [streamed, ← List.map_uncurry_zip_eq_zipWith, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun q m => ?_)
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩, stop⟩ := ok.parts q m
  have top := ok.part_in m
  have pos := Nat.two_pow_pos k
  rw [pow] at hf hg
  simp only [Function.uncurry, hf, hg, pow, Nat.mul_div_cancel_left _ pos] at stop ⊢
  split_ifs with h
  · obtain ⟨s, rfl⟩ : ∃ s, u = f + s := Nat.exists_eq_add_of_le (by by_contra; nlinarith)
    rw [mul_add] at h
    rw [sum_eq_single s (by simp +contextual [eq_comm]) fun n => absurd (mem_range.2 ((under_ceilDiv pos).2 (by omega))) n, if_pos rfl, one_mul,
      show 2 ^ k * g + (2 ^ k * (f + s) + l - 2 ^ k * f) = 2 ^ k * (g + s) + l by rw [mul_add, mul_add]; omega, weight_split _ _ lt, eq]
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ k) ?_
    have := le_two_pow L.length
    rw [← pow_add, List.length_drop, Nat.add_sub_cancel' le, len, pow_add, mul_add]; omega
  · rw [sum_eq_zero fun s hs => ?_, mul_zero]
    rw [if_neg, zero_mul]; rintro rfl
    have hs := (under_ceilDiv pos).1 (mem_range.1 hs)
    rw [mul_add] at h inside
    rcases stop with ⟨n, hn⟩ | e
    · rw [hn] at hs h; have := Nat.lt_of_mul_lt_mul_left hs
      exact h ⟨by omega, by nlinarith⟩
    · omega
omit ok in
theorem _root_.Readable.WordBlock.at_lt (b : WordBlock) {j1 s run i k} (h1 : j1 < b.table.J1) (h2 : s < b.slices) (h3 : run < b.many) (h4 : i < 2 ^ b.size) (h5 : k < 2 ^ b.width) :
    2 ^ b.width * i + k < 2 ^ (b.size + b.width) ∧ b.at j1 s run i k < b.address + b.words := by
  have step {n h l m : ℕ} (a : l < n) (c : h < m) : n * h + l < m * n := by nlinarith
  have low : 2 ^ b.width * i + k < 2 ^ (b.size + b.width) := pow_add 2 _ _ ▸ step h5 h4
  exact ⟨low, Nat.add_lt_add_left (step low (step h3 (step h2 h1))) _⟩
/-- eq at an address of a block. -/
theorem on_block {r : List E} (len : r.length = 6 + log2 L.length) {b} (m : b ∈ L.blocks) {j1 s run i k} (h1 : j1 < b.table.J1) (h2 : s < b.slices)
    (h3 : run < b.many) (h4 : i < 2 ^ b.size) (h5 : k < 2 ^ b.width) {high onUnit middle : ℕ → E}
    (eq : ∀ i < 2 ^ (r.drop (log2 L.unit)).length, high i = weight (r.drop (log2 L.unit)) i)
    (eq' : ∀ i < 2 ^ ((r.take (log2 L.unit)).drop (b.size + b.width)).length, middle i = weight ((r.take (log2 L.unit)).drop (b.size + b.width)) i)
    (units : ∀ u < ceilDiv L.firsts.getLast! L.unit, onUnit u = (L.parts.zipWith (fun q first =>
      ∑ s ∈ range (ceilDiv (64 * q.2) L.unit), (if u = first / L.unit + s then 1 else 0) * high (64 * q.1 / L.unit + s)) L.firsts).sum) :
    L.streamed (weight r) (b.at j1 s run i k) = (∑ u ∈ range (ceilDiv L.firsts.getLast! L.unit), ∑ j ∈ range (L.unit / 2 ^ (b.size + b.width)),
      (if b.address / 2 ^ (b.size + b.width) + b.number j1 s run = L.unit / 2 ^ (b.size + b.width) * u + j then 1 else 0) * onUnit u * middle j) *
      (weight (r.take b.width) k * weight ((r.take (b.size + b.width)).drop b.width) i) := by
  obtain ⟨-, -, ⟨f, hf⟩, stop, le, pow, top⟩ := ok.blocks b m
  obtain ⟨low, lt⟩ := b.at_lt h1 h2 h3 h4 h5
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le le
  have wide : b.width ≤ b.size + b.width := by omega
  rw [WordBlock.at] at lt ⊢
  generalize b.size + b.width = n at *
  rw [hd] at eq eq' pow top
  have pos := Nat.two_pow_pos n
  have cut : L.unit / 2 ^ n = 2 ^ d := by rw [pow, pow_add, Nat.mul_div_cancel_left _ pos]
  obtain ⟨u, j, hj, e⟩ : ∃ u j, j < 2 ^ d ∧ f + b.number j1 s run = 2 ^ d * u + j := ⟨_, _, Nat.mod_lt _ (Nat.two_pow_pos d), (Nat.div_add_mod ..).symm⟩
  have at' : b.address + (2 ^ n * b.number j1 s run + (2 ^ b.width * i + k)) = 2 ^ (n + d) * u + (2 ^ n * j + (2 ^ b.width * i + k)) := by
    rw [hf, ← add_assoc, ← mul_add, e]; ring
  rw [at'] at lt ⊢
  have hu : u < ceilDiv L.firsts.getLast! L.unit := (under_ceilDiv (pow ▸ Nat.two_pow_pos _)).2 (by rw [pow]; omega)
  rw [ok.on_unit len pow (by omega) (by rw [pow_add]; nlinarith) (by omega) eq, ← units u hu, weight_split _ _ low, weight_split _ _ h5, cut, hf,
    Nat.mul_div_cancel_left _ pos, e, sum_eq_single_of_mem u (mem_range.2 hu) fun v _ ne => sum_eq_zero fun x hx => ?_,
    sum_eq_single_of_mem j (mem_range.2 hj) (by simp +contextual [eq_comm]), eq' j (by rwa [List.length_drop, List.length_take_of_le (by omega), Nat.add_sub_cancel_left])]
  · simp only [List.take_take, Nat.min_eq_left wide, Nat.le_add_right, Nat.min_eq_left, if_true]; ring
  · rw [if_neg fun e => ne ?_, zero_mul, zero_mul]
    have := congrArg (· / 2 ^ d) e
    simpa [Nat.mul_add_div, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt (mem_range.1 hx), eq_comm] using this
/-- eq on an island. -/
theorem on_island {ks point : List E} (six : ks.length = 6) (len : point.length = log2 L.length) {q} (m : q ∈ L.islands.zip folded) {onRoom : ℕ → E}
    (eq : ∀ i < 2 ^ (point.drop (log2 q.2 - 6)).length, onRoom i = weight (point.drop (log2 q.2 - 6)) i) :
    (ks ++ point.take (log2 q.2 - 6)).length = log2 q.2 ∧ ∀ i < q.2, islandAt (weight (ks ++ point)) q.1 i = weight (ks ++ point.take (log2 q.2 - 6)) i *
      ∑ h ∈ range 2, Bin.y ^ h * onRoom (q.1.1 / 2 ^ (log2 q.2 - 6) + (q.1.2 - q.1.1) / 2 ^ (log2 q.2 - 6) * h) := by
  obtain ⟨pos, whole, le, ⟨u, hu⟩, v, hv⟩ := ok.islands q m
  have top := ok.island_in m
  have a := le_two_pow q.2; have c := le_two_pow L.length
  obtain ⟨n, hn⟩ : ∃ n, log2 q.2 = 6 + n := Nat.exists_eq_add_of_le ((Nat.pow_le_pow_iff_right one_lt_two).1 (by omega))
  have short : n ≤ point.length := by
    have : log2 q.2 ≤ 6 + log2 L.length := Nat.clog_le_of_le_pow (by rw [pow_add]; omega)
    omega
  rw [hn] at eq hu hv a ⊢
  rw [Nat.add_sub_cancel_left] at eq ⊢
  refine ⟨by simp [six, short], fun i hi => ?_⟩
  have hu' : q.1.1 = 2 ^ n * u := by rw [pow_add, mul_assoc] at hu; omega
  have hv' : q.1.2 = 2 ^ n * v := by rw [pow_add, mul_assoc] at hv; omega
  have pos' := Nat.two_pow_pos n
  have uv : u ≤ v := Nat.le_of_mul_le_mul_left (hu' ▸ hv' ▸ le) pos'
  have small : v < 2 ^ (point.drop n).length := Nat.lt_of_mul_lt_mul_left (a := 2 ^ n) (by
    rw [← pow_add, List.length_drop, Nat.add_sub_cancel' short, len]; omega)
  rw [islandAt, hu, hv, weight_split _ _ (by omega), weight_split _ _ (by omega), hu', hv', ← Nat.mul_sub, Nat.mul_div_cancel_left _ pos', Nat.mul_div_cancel_left _ pos', ← six]
  simp [sum_range_succ, uv, eq v small, eq u (by omega), List.take_length_add_append, List.drop_length_add_append]
  ring
end RootLayout.Fits
end Readable
