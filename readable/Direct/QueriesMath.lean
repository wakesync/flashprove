-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The places that the column queries pick, on plain values. -/
import Direct.Slab
import KL.ShortRules
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct
open Finset KL
variable {F : Type} [Field F]

/-- The place that the offset d picks from group i of a chunk with A places. -/
def pickIn (g A i d : ℕ) : ℕ := g * i + d % g % min g (A - g * i)
theorem lt_ceilDiv {g A i : ℕ} (g0 : 0 < g) : i < ceilDiv A g ↔ g * i < A := by
  rw [ceilDiv, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le g0, add_one_mul, mul_comm]; omega
theorem pickIn_lt {g A i : ℕ} (g0 : 0 < g) (h : i < ceilDiv A g) (d) : pickIn g A i d < A ∧ pickIn g A i d < g * i + g := by
  have := (lt_ceilDiv g0).1 h; have := Nat.mod_lt (d % g) (show 0 < min g (A - g * i) by omega); unfold pickIn; omega
/-- The number of group i of a chunk. -/
def Slab.group (t : Slab) (g chunk i : ℕ) : ℕ := t.first / g + t.blocks * 512 / g * chunk + i
namespace Layout
variable (L : Layout) (g : ℕ) (β : ℕ → ℕ)
def Short (γ : ℕ) (t : Slab) : Prop := t ∈ L.tables ∧ t.A % g ≠ 0 ∧ ∃ j1 < t.J1, ∃ j2 < t.J2, γ = t.group g (t.J2 * j1 + j2) (t.A / g)
/-- The number that the offsets β pick from group γ. -/
def spot (side γ : ℕ) : ℕ := g * γ + β (L.sides * γ + side) % g % if h : ∃ t, L.Short g γ t then h.choose.A % g else g
/-- The place a that is picked from group i of a chunk. -/
def picked (t : Slab) (side j1 j2 i : ℕ) : ℕ := pickIn g t.A i (β (L.sides * t.group g (t.J2 * j1 + j2) i + side))
/-- The sum of u at the picked numbers under weights by offset. -/
def atSpots (c : ℕ → F) (u : Row F) : F := ∑ γ ∈ range (L.numbers / g), ∑ side ∈ range L.sides, c (L.sides * γ + side) * u side (L.spot g β side γ)
/-- The same weights by number. -/
def onSpots (c : ℕ → F) : Row F := fun side x => if x = L.spot g β side (x / g) then c (L.sides * (x / g) + side) else 0

variable {L g} (ok : L.Ok) (hg : g ∣ 64) {t s : Slab} {j1 j2 k1 k2 a b i : ℕ}
private theorem blocks_le (t : Slab) : t.A ≤ t.blocks * 512 := by unfold Slab.blocks ceilDiv; omega
private theorem number_lt (h1 : j1 < t.J1) (h2 : j2 < t.J2) (h : a < t.blocks * 512) : t.number j1 j2 a < t.first + t.span := by
  have := Lot.pair_lt (Lot.pair_lt h1 h2) h; simp only [Slab.number, Slab.span, mul_assoc] at *; omega
include ok in
private theorem number_inj (mt : t ∈ L.tables) (ms : s ∈ L.tables) (h1 : j1 < t.J1) (h2 : j2 < t.J2) (h : a < t.blocks * 512)
    (g1 : k1 < s.J1) (g2 : k2 < s.J2) (h' : b < s.blocks * 512) (e : t.number j1 j2 a = s.number k1 k2 b) :
    t = s ∧ j1 = k1 ∧ j2 = k2 ∧ a = b := by
  have p := number_lt h1 h2 h; have q := number_lt g1 g2 h'
  obtain rfl : t = s := by
    by_contra n
    have := (@List.Pairwise.forall _ _ _ ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ ok.apart _ mt _ ms n).2
    unfold Slab.number at *; omega
  simp only [Slab.number, add_assoc, Nat.add_left_cancel_iff, mul_assoc] at e
  rw [mul_comm, mul_comm (k1 * _ + _), digit_eq h h', mul_comm, mul_comm k1, digit_eq h2 g2] at e; tauto
include ok hg
theorem group_eq (mt : t ∈ L.tables) (j1 j2 i r) : g * t.group g (t.J2 * j1 + j2) i + r = t.number j1 j2 (g * i + r) := by
  have d : g ∣ 512 := hg.trans (by decide)
  rw [Slab.group, mul_add, mul_add, ← mul_assoc, Nat.mul_div_cancel' (d.trans (ok.each t mt).1), Nat.mul_div_cancel' (d.mul_left _), Slab.number]; ring
theorem group_lt (mt : t ∈ L.tables) (h1 : j1 < t.J1) (h2 : j2 < t.J2) (hi : i < ceilDiv t.A g) : t.group g (t.J2 * j1 + j2) i < L.numbers / g := by
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  have := number_lt h1 h2 (((lt_ceilDiv g0).1 hi).trans_le (blocks_le t)); have := (ok.each t mt).2.1; have := ok.room
  have := group_eq ok hg mt j1 j2 i 0
  refine Nat.lt_of_mul_lt_mul_left (a := g) ?_
  rw [Nat.mul_div_cancel' ((hg.trans (Dvd.dvd.mul_left (by decide) _)).trans ok.numbers)]; simp only [add_zero] at this; omega
theorem group_inj (mt : t ∈ L.tables) (ms : s ∈ L.tables) (h1 : j1 < t.J1) (h2 : j2 < t.J2) (h : a < ceilDiv t.A g)
    (g1 : k1 < s.J1) (g2 : k2 < s.J2) (h' : b < ceilDiv s.A g) (e : t.group g (t.J2 * j1 + j2) a = s.group g (s.J2 * k1 + k2) b) :
    t = s ∧ j1 = k1 ∧ j2 = k2 ∧ a = b := by
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  have := number_inj ok mt ms h1 h2 (((lt_ceilDiv g0).1 h).trans_le (blocks_le t)) g1 g2 (((lt_ceilDiv g0).1 h').trans_le (blocks_le s))
    (by simpa [e] using (group_eq ok hg mt j1 j2 a 0).symm.trans (e ▸ group_eq ok hg ms k1 k2 b 0))
  simpa [g0.ne'] using this
omit ok in
theorem last_lt (h : t.A % g ≠ 0) : t.A / g < ceilDiv t.A g := by
  rw [lt_ceilDiv (Nat.pos_of_dvd_of_pos hg (by decide))]; have := Nat.div_add_mod t.A g; omega
theorem size_eq (mt : t ∈ L.tables) (h1 : j1 < t.J1) (h2 : j2 < t.J2) (hi : i < ceilDiv t.A g) :
    (if h : ∃ s, L.Short g (t.group g (t.J2 * j1 + j2) i) s then h.choose.A % g else g) = min g (t.A - g * i) := by
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  have := Nat.div_add_mod t.A g; have := Nat.mod_lt t.A g0
  split_ifs with h
  · obtain ⟨m, n, k1, g1, k2, g2, e⟩ := h.choose_spec
    obtain ⟨e, -, -, e'⟩ := group_inj ok hg mt m h1 h2 hi g1 g2 (last_lt hg n) e
    rw [← e] at e' ⊢; subst e'; omega
  · refine (min_eq_left (not_lt.1 fun l => h ⟨t, mt, ?_⟩)).symm
    have := (lt_ceilDiv g0).1 hi
    obtain rfl : i = t.A / g := (Nat.div_eq_of_lt_le (by rw [mul_comm]; omega) (by rw [add_one_mul, mul_comm]; omega)).symm
    exact ⟨by omega, j1, h1, j2, h2, rfl⟩
theorem spot_eq (mt : t ∈ L.tables) (h1 : j1 < t.J1) (h2 : j2 < t.J2) (hi : i < ceilDiv t.A g) (side) :
    L.spot g β side (t.group g (t.J2 * j1 + j2) i) = t.number j1 j2 (L.picked g β t side j1 j2 i) := by
  rw [spot, size_eq ok hg mt h1 h2 hi, group_eq ok hg mt]; rfl
omit ok in
theorem spot_div (side γ) : L.spot g β side γ / g = γ := by
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  rw [spot, mul_comm]; exact (Lot.pair_div ((Nat.mod_le ..).trans_lt (Nat.mod_lt _ g0))).1

/-- **The luck of the column queries.** -/
theorem catches {n e} (room : L.numbers / g * L.sides ≤ n) (whole : 128 ∣ n) (P : ℕ → ℕ → Prop) (far : ¬ L.But e P)
    (gaps : ∀ side < L.sides, ∀ x < L.numbers, ¬ L.Placed x → P side x) :
    Pr [3 * n / 128] (fun raw => ∀ t j1 j2 i, t ∈ L.tables → j1 < t.J1 → j2 < t.J2 → i < ceilDiv t.A g → ∀ side < L.sides,
      P side (t.number j1 j2 (L.picked g (digitAt true (byteOf (raw 0))) t side j1 j2 i))) ≤ up ((((g - 1 : ℕ) : ℚ≥0) / g) ^ (e + 1)) := by
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  have S0 : 0 < L.sides := by have := ok.sides; omega
  let B := (range L.sides ×ˢ range L.numbers).filter fun z => ¬ P z.1 z.2
  let φ (z : ℕ × ℕ) := (z.2 / g * L.sides + z.1) * g + z.2 % g
  have low {z} (m : z ∈ B) : z.1 < L.sides ∧ ∃ t j1 j2 i, t ∈ L.tables ∧ j1 < t.J1 ∧ j2 < t.J2 ∧ i < ceilDiv t.A g ∧
      z.2 / g = t.group g (t.J2 * j1 + j2) i ∧ z.2 % g < min g (t.A - g * i) := by
    simp only [B, mem_filter, mem_product, mem_range] at m
    obtain ⟨t, j1, j2, a, ⟨mt, h1, h2, h⟩, e⟩ := not_not.1 (mt (gaps _ m.1.1 _ m.1.2) m.2)
    have := Nat.div_add_mod a g; have r := Nat.mod_lt a g0
    rw [← this, ← group_eq ok hg mt, mul_comm] at e
    exact ⟨m.1.1, t, j1, j2, a / g, mt, h1, h2, (lt_ceilDiv g0).2 (by omega), e ▸ (Lot.pair_div r).1, by rw [e, (Lot.pair_div r).2]; omega⟩
  have many : e < #(B.image φ) := by
    rw [card_image_of_injOn fun y m z m' q => ?_]
    · exact not_le.1 fun le => far ⟨B, le, fun side a x b n => not_not.1 fun p => n (by simp [B, a, b, p])⟩
    simp only [φ, mul_comm _ g, mul_comm _ L.sides, digit_eq (Nat.mod_lt _ g0) (Nat.mod_lt _ g0), digit_eq (low m).1 (low m').1] at q
    exact Prod.ext q.1.2 (by rw [← Nat.div_add_mod y.2 g, q.1.1, q.2, Nat.div_add_mod])
  have := offsets_catch (counts := [3 * n / 128]) (G := L.numbers / g * L.sides) (j := 1) (l := 0) (n := n) (packed := true) hg
    (by simp [digitBytes]; omega) (fun b => if h : ∃ t, L.Short g (b / L.sides) t then h.choose.A % g else g) _ (fun x m => by
      obtain ⟨z, m', rfl⟩ := mem_image.1 m; obtain ⟨a, t, j1, j2, i, mt, h1, h2, hi, q, r⟩ := low m'
      simp only [φ, Lot.pair_div (Nat.mod_lt _ g0), Lot.pair_div a, q, size_eq ok hg mt h1 h2 hi]
      exact ⟨Lot.pair_lt (group_lt ok hg mt h1 h2 hi) a, r⟩) many (·.2) (fun _ _ q => Prod.ext (Subsingleton.elim ..) (Fin.ext q))
    fun γ => γ.2.2.trans_le room
  rw [one_mul] at this
  refine (Pr_mono fun raw h γ m => ?_).trans this
  obtain ⟨z, m, q⟩ := mem_image.1 m; obtain ⟨a, t, j1, j2, i, mt, h1, h2, hi, e, -⟩ := low m
  simp only [φ, mul_comm _ g, digit_eq (Nat.mod_lt _ g0) ((Nat.mod_le ..).trans_lt (Nat.mod_lt _ g0))] at q
  refine (mem_filter.1 m).2 ?_
  have := h t j1 j2 i mt h1 h2 hi _ a
  rw [← q.1, (Lot.pair_div a).1] at q
  rwa [← spot_eq _ ok hg mt h1 h2 hi, ← e, spot, mul_comm L.sides, ← q.2, Nat.div_add_mod] at this

theorem sum_onSpots (c : ℕ → F) (u : Row F) : ∑ side ∈ range L.sides, ∑ x ∈ range L.numbers, L.onSpots g β c side x * u side x = L.atSpots g β c u := by
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  have d : g ∣ L.numbers := (hg.trans (Dvd.dvd.mul_left (by decide) _)).trans ok.numbers
  rw [atSpots, sum_comm (s := range (L.numbers / g))]
  refine sum_congr rfl fun side _ => ?_
  simp only [onSpots, ite_mul, zero_mul, ← sum_filter]
  refine sum_nbij' (· / g) (L.spot g β side) (fun x m => ?_) (fun γ m => ?_) (fun x m => (mem_filter.1 m).2.symm) (fun γ _ => spot_div β hg ..)
    fun x m => by rw [← (mem_filter.1 m).2]
  · exact mem_range.2 (Nat.div_lt_div_of_lt_of_dvd d (mem_range.1 (mem_filter.1 m).1))
  · exact mem_filter.2 ⟨mem_range.2 (Nat.lt_of_div_lt_div (c := g) (by rw [spot_div β hg]; exact mem_range.1 m)), by rw [spot_div β hg]⟩
/-- A weight on one offset of a table reads u at the place that it picks. -/
theorem atSpots_one (mt : t ∈ L.tables) (h1 : j1 < t.J1) (h2 : j2 < t.J2) (hi : i < ceilDiv t.A g) {side} (hs : side < L.sides) (u : Row F) :
    L.atSpots g β (fun b => if b = L.sides * t.group g (t.J2 * j1 + j2) i + side then 1 else 0) u =
      u side (t.number j1 j2 (L.picked g β t side j1 j2 i)) := by
  rw [atSpots, sum_eq_single_of_mem _ (mem_range.2 (group_lt ok hg mt h1 h2 hi)) fun γ _ n => sum_eq_zero fun x m => by
    simp [digit_eq (mem_range.1 m) hs, n], sum_eq_single_of_mem _ (mem_range.2 hs) fun x m n => by simp [n], spot_eq β ok hg mt h1 h2 hi]
  simp
/-- All groups count as whole, and a further sum mends the short ones. -/
theorem atSpots_eq (c : ℕ → F) (u : Row F) : L.atSpots g β c u =
    ∑ γ ∈ range (L.numbers / g), ∑ side ∈ range L.sides, c (L.sides * γ + side) * u side (g * γ + β (L.sides * γ + side) % g) +
    ((L.tables.filter (·.A % g ≠ 0)).map fun t => ∑ side ∈ range L.sides, ∑ j1 ∈ range t.J1, ∑ j2 ∈ range t.J2,
      let γ := t.group g (t.J2 * j1 + j2) (t.A / g); let d := β (L.sides * γ + side) % g
      c (L.sides * γ + side) * (u side (g * γ + d % (t.A % g)) - u side (g * γ + d))).sum := by
  have g0 := Nat.pos_of_dvd_of_pos hg (by decide)
  let f γ := ∑ side ∈ range L.sides, c (L.sides * γ + side) * (u side (L.spot g β side γ) - u side (g * γ + β (L.sides * γ + side) % g))
  have once : L.tables.Nodup := ok.apart.imp fun h (e : _ = _) => h.1 (congrArg _ e)
  rw [← sub_eq_iff_eq_add', atSpots, ← sum_sub_distrib, ← List.sum_toFinset _ (once.filter _)]
  trans ∑ γ ∈ range (L.numbers / g), f γ; · simp only [f, mul_sub, sum_sub_distrib]
  trans ∑ z ∈ (L.tables.filter (·.A % g ≠ 0)).toFinset.sigma fun t => range t.J1 ×ˢ range t.J2, f (z.1.group g (z.1.J2 * z.2.1 + z.2.2) (z.1.A / g))
  · symm
    refine sum_of_injOn (fun z => z.1.group g (z.1.J2 * z.2.1 + z.2.2) (z.1.A / g)) (fun ⟨t, j1, j2⟩ m ⟨s, k1, k2⟩ m' e => ?_) (fun z m => ?_) (fun γ _ n => ?_) fun _ _ => rfl
    · simp at m m'
      obtain ⟨rfl, rfl, rfl, -⟩ := group_inj ok hg m.1.1 m'.1.1 m.2.1 m.2.2 (last_lt hg m.1.2) m'.2.1 m'.2.2 (last_lt hg m'.1.2) e; rfl
    · simp at m; exact mem_range.2 (group_lt ok hg m.1.1 m.2.1 m.2.2 (last_lt hg m.1.2))
    · refine sum_eq_zero fun side _ => ?_
      rw [spot, dif_neg fun ⟨t, m, r, j1, h1, j2, h2, e⟩ => n ⟨⟨t, j1, j2⟩, by simp [m, r, h1, h2], e.symm⟩, Nat.mod_mod, sub_self, mul_zero]
  rw [sum_sigma]
  refine sum_congr rfl fun t m => ?_
  simp at m
  rw [sum_product, sum_comm (s := range L.sides)]
  refine sum_congr rfl fun j1 h1 => ?_
  rw [sum_comm (s := range L.sides)]
  refine sum_congr rfl fun j2 h2 => sum_congr rfl fun side _ => ?_
  have := Nat.div_add_mod t.A g; have := Nat.mod_lt t.A g0
  simp only [spot, size_eq ok hg m.1 (mem_range.1 h1) (mem_range.1 h2) (last_lt hg m.2), show min g (t.A - g * (t.A / g)) = t.A % g by omega]
end Layout
end Readable.Direct
