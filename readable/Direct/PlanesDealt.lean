-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The arrays that the fixed string makes, and the gathers on them. -/
import Direct.PlanesGather
namespace Readable
open Finset KL KL.Run
section
variable {R : Type} [CommRing R] {D : Deal} {S c x k : ℕ}
theorem cube_spells (good : D.Good S) (hk : D.k = k) (dvd : 2 ^ k * c ∣ S) (hx : x < S) {g : Gather} (hg : g =
    ⟨k + 1, S / 2 ^ k / c, c⟩) (first)
    {sign : R} {slot : ℕ → R} {half : ℕ → ℕ → R} (h1 : sign = D.sign x)
    (h2 : ∀ t < g.room * c * 2 ^ k, slot t = if t = D.sl x / 2 then 1 else 0)
    (h3 : ∀ a < 2 ^ k, ∀ q < k + 1, half a q = if inHalf k a q then 1 else 0) :
    let plane row := g.planeAt first row (fun q => ∑ y ∈ range g.room, ∑ o ∈ range c, ∑ a ∈ range (2 ^ k),
      sign * slot (2 ^ k * (c * y + o) + a) * half a q) fun y o => ∑ a ∈ range (2 ^ k), slot (2 ^ k * (c * y + o) + a)
    g.Spells first plane (D.share x) (D.cube x / c) (D.cube x % c) ∧ ∀ row, row < first ∨ first + g.planes ≤ row → plane row =
      0 := by
  obtain ⟨n, rfl⟩ := dvd
  have c0 : 0 < c := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hx))
  have k0 : 0 < 2 ^ k := by positivity
  have room : n ≤ g.room := by
    rw [hg, Gather.room, Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity)]; exact le_log2 n
  have w := good.slot x hx
  have v : g.values = k + 1 := hg ▸ rfl
  have p : g.parts = c := hg ▸ rfl
  simp only [Deal.cube, hk]
  refine g.spells first ((Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (mul_assoc (2 ^ k) c n ▸ w))).trans_le room)
    ((Nat.mod_lt _ c0).trans_eq p.symm)
    (fun q hq => ?_) fun y hy o ho => ?_
  · have := sum_range_mul (fun t => sign * slot t * half (t % 2 ^ k) q) (g.room * c) (2 ^ k)
    rw [sum_range_mul _ g.room c] at this
    refine .trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun a m => by
      rw [(split_at (mem_range.1 m)).2]) (this.symm.trans ?_)
    rw [sum_congr rfl fun t m => by rw [h2 t (mem_range.1 m), mul_comm sign, mul_assoc], sum_same (w.trans_le (by
      rw [mul_comm _ (2 ^ k), mul_assoc, mul_comm g.room]; gcongr)), h3 _ (Nat.mod_lt _ k0) q (v ▸ hq), h1, Deal.share, hk]
    split <;> simp
  · rw [p] at ho
    rw [sum_congr rfl fun a m => (h2 _ (below (below hy ho) (mem_range.1 m))).trans (if_congr (Q := a = D.sl x / 2 % 2 ^ k ∧
      y = D.sl x / 2 / 2 ^ k / c ∧ o = D.sl x / 2 / 2 ^ k % c) ?_ rfl rfl)]
    · simp [ite_and, Nat.mod_lt _ k0]
    refine ⟨fun e => by simp only [← e, split_at (mem_range.1 m), split_at ho, and_self], fun ⟨a, b, d⟩ => by
      simp only [a, b, d, Nat.div_add_mod]⟩
theorem mix_spells (good : D.Good S) {n f} (hn : D.blocks = 2 * n) {g : Gather} (hg : g = ⟨16, n, 2⟩) {letter target : ℕ →
    R} {block : ℕ → ℕ → R}
    (h1 : ∀ l < 16, letter l = D.letterOf f l) (h2 : ∀ t < 2 * g.room, target t = if t = g.room * (D.blockOf f / n) +
      D.blockOf f % n then 1 else 0)
    (h3 : ∀ b < g.room, ∀ h < 2, block b h = ∑ y ∈ range g.cells, (if b = y then 1 else 0) * target (g.room * h + y)) :
    g.Spells 0 (g.planeAt 0 · letter block) (D.letterOf f) (D.blockOf f % g.cells) (D.blockOf f / g.cells) := by
  have lt : D.blockOf f < 2 * n := hn ▸ good.block f
  have room : g.cells ≤ g.room := le_log2 _
  have e : g.cells = n := hg ▸ rfl
  have m := Nat.mod_lt (D.blockOf f) (show 0 < n by omega)
  rw [e] at room h3 ⊢
  refine (g.spells 0 (m.trans_le room) (hg ▸ Nat.div_lt_of_lt_mul (by simpa [mul_comm] using lt)) (hg ▸ h1) fun b hb h hh => ?_).1
  replace hh : h < 2 := by simpa [hg] using hh
  rw [h3 b hb h hh]
  by_cases u : b < n
  · rw [sum_same' u, h2 _ (below hh hb)]; exact if_congr ((digit_eq hb (m.trans_le room)).trans and_comm) rfl rfl
  · rw [if_neg (by omega)]; exact sum_eq_zero fun y m => by rw [if_neg (by have := mem_range.1 m; omega), zero_mul]
end
namespace Matrix
variable {A : Matrix} {c : ℕ} (fits : A.Fits c) (string : Raw) {j : ℕ} (hj : j < 3)
include fits hj
theorem deal_eq : A.kind.shape.deal j = A.dealings[j]! ∧ A.dealings[j]! ∈ A.dealings ∧
    A.sums[j]! = 16 * blocksOf A.places A.dealings[j]! ∧ (A.gathers c)[j]! =
      (⟨A.dealings[j]!.1 + 1, A.places / 2 ^ A.dealings[j]!.1 / c, c⟩, ⟨16, A.inHalf j, 2⟩) := by
  obtain ⟨x, y, z, e⟩ := List.length_eq_three.1 fits.2.1
  interval_cases j <;> simp [kind, MatKind.shape, Shape.deal, e, sums, gathers, inHalf, blocksOf, ceilDiv, firstSums, mul_comm]
theorem deal_ok (s) : let D := (A.side string s).deal j
    D.Good A.places ∧ D.k = A.dealings[j]!.1 ∧ D.blocks = 2 * A.inHalf j ∧ A.kind.shape.firsts j = A.firstSums D.k := by
  obtain ⟨a, b, d, -⟩ := dealt_ok fits.1 (bytesOf (string (matrices.idxOf A))) (A.kind.skip + s) j
  obtain ⟨e, -, f, -⟩ := deal_eq fits hj
  have := blocks_ok fits hj
  rw [e] at b d
  refine ⟨a, b, d.trans (show blocksOf A.places _ = _ by omega), ?_⟩
  rw [Shape.firsts, e, show ((A.side string s).deal j).k = _ from b, mul_comm]; rfl
omit fits hj
/-- The generator has the matrix under this number, and its planes. -/
def Listed (A : Matrix) {p} (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) (kind : ℕ) : Prop :=
  ∃ kinds : Kinds, (∀ code, gen (kind + 2 ^ 24 * code) = kinds.gen p (kind + 2 ^ 24 * code)) ∧ kinds.lookup kind = some A.kind ∧
    ∀ q ∈ kinds, q.1 < 2 ^ 24
theorem listed_used {p} {gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p} {used} (few : used.length ≤ 2 ^ 21)
    (h : ∀ kind, kind % 2 ^ 24 < 2 ^ 22 → gen kind = (Indexed.planes used).kinds.gen p kind) {i} (hi : i < used.length) :
    used[i].Listed gen (2 ^ 21 + i) := by
  refine ⟨_, fun _ => h _ (by omega), List.lookup_eq_some_iff.2 ⟨(Indexed.planes used).kinds.take i,
    (Indexed.planes used).kinds.drop (i + 1),
    ?_, fun q m => ?_⟩, fun q m => ?_⟩
  · conv_lhs => rw [← List.take_append_drop i (Indexed.planes used).kinds, List.drop_eq_getElem_cons (by simpa [Indexed.kinds])]
    simp [Indexed.kinds]
  · obtain ⟨n, u, rfl⟩ := List.getElem_of_mem m
    simp [Indexed.kinds] at u ⊢; omega
  · obtain ⟨n, u, rfl⟩ := List.mem_mapIdx.1 m; dsimp only; omega
include fits in
theorem drawn_val {p} [Big p] {G : Ground p} {kind} (h : A.Listed G.gen kind) {code rows cols i t} (pos : 0 < code) (hi :
    i < rows) (ht : t < cols) :
    (Made.matrix (kind + 2 ^ 24 * code) (tops [rows, cols]) (2 ^ 127 * rows)).val G.gen (string (matrices.idxOf A)) [i, t] =
      (A.kind.plane (A.side string) code i t : ℤ) := by
  obtain ⟨kinds, gen, found, small⟩ := h
  have none : kinds.lookup (kind + 2 ^ 24 * code) = none := List.lookup_eq_none_iff.2 fun q m => by have := small q m; simp; omega
  have := plane_val (G := { G with gen := kinds.gen p }) (made := [(0, matrices.idxOf A,
    .matrix (kind + 2 ^ 24 * code) (tops [rows, cols]) (2 ^ 127 * rows))]) rfl string 0 (id := 0)
    (o := (matrices.idxOf A, kind, code)) (k := A.kind) (rows := rows) (cols := cols)
    (by simpa [Kinds.find, found, fits.1, Option.filter] using by simp [MatKind.shelves, Matrix.kind])
    (decide_eq_true ⟨rfl, small _ (mem_of_lookup found), by simp only [Kinds.find, none]; rfl, by omega⟩) hi t
  rw [if_pos (by omega)] at this
  simp only [Made.val, gen]; exact this
end Matrix
end Readable
