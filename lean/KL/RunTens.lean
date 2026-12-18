-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RunTens.lean: products over digits, and the turns that ties leave. -/
import KL.RunNest
import KL.AlgebraRw
set_option linter.unusedSectionVars false
namespace KL.Run
open Finset
variable {F : Type} [CommRing F] [Loops F] [Loops.Ok F]

theorem div_add {L q r : ℕ} (h : r < L) : (L * q + r) / L = q ∧ (L * q + r) % L = r := by
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp
theorem same_run {L x s : ℕ} (h : s = 0 ∨ L = 0 ∨ x % L + s < L) : (x + s) / L = x / L ∧ (x + s) % L = x % L + s := by
  rcases h with rfl | rfl | h
  · simp
  · simp
  · have := div_add (q := x / L) h; rwa [← add_assoc, Nat.div_add_mod] at this
theorem cuts_eq {L d : ℕ} {k} (G : ℕ → ℕ → ℕ → F) (hk : ∀ q r i m, k q r i m = ∑ j ∈ range m, G q (r + d * j) (i + j)) :
    ∀ fuel x i n acc, n ≤ fuel → cuts L d k fuel x i n acc = acc + ∑ j ∈ range n, G ((x + d * j) / L) ((x + d * j) % L) (i + j)
  | 0, _, _, n, _, h => by simp [cuts, Nat.le_zero.1 h]
  | fuel + 1, x, i, n, acc, h => by
    rw [cuts]
    split; · simp [*]
    generalize hm : (if d = 0 ∨ L = 0 then n else min n ((L - x % L + d - 1) / d)) = m
    have key : 0 < m ∧ m ≤ n ∧ ∀ j < m, d * j = 0 ∨ L = 0 ∨ x % L + d * j < L := by
      subst hm; split
      · exact ⟨by omega, le_rfl, fun j _ => by rcases ‹_ ∨ _› with rfl | rfl <;> simp⟩
      · have c (j) := ceil_le (a := L) (y := x % L) (d := d) (i := j) (by omega)
        have := Nat.mod_lt x (show 0 < L by omega)
        have := c 0
        exact ⟨by omega, by omega, fun j hj => by have := c j; omega⟩
    simp only [hm]
    rw [cuts_eq G hk fuel _ _ _ _ (by omega), hk, add_assoc]
    conv_rhs => rw [← Nat.add_sub_cancel' key.2.1, sum_range_add]
    simp only [mul_add, add_assoc]
    congr 2
    exact sum_congr rfl fun j hj => by have := same_run (key.2.2 j (mem_range.1 hj)); rw [this.1, this.2]
theorem runs_eq {d : ℕ} {f} (g : ℕ → F) (hf : ∀ t x i n, f t x i n = ∑ j ∈ range n, Tens.at t (x + d * j) * g (i + j)) :
    ∀ (t : Tens F) x i n, t.runs d f x i n = ∑ j ∈ range n, t.at (x + d * j) * g (i + j)
  | .one, _, _, _ => hf ..
  | .last _, _, _, _ => hf ..
  | .step L o a t b, x, i, n => by
    rw [Tens.runs, cuts_eq (fun q r i => o.at (a + q) * t.at (b + r) * g i) (fun q r i m => by simp only [runs_eq g hf t, mul_sum, mul_assoc, add_assoc]) _ _ _ _ _ le_rfl, zero_add]; rfl
theorem series_eq (c : F) (n : ℕ) : series c n = ∑ i ∈ range n, c ^ i := by
  have two (c : F) (m) : (1 + c) * ∑ i ∈ range m, (c * c) ^ i = ∑ i ∈ range (m * 2), c ^ i := by
    rw [sum_grid, mul_sum]; exact sum_congr rfl fun i _ => by simp [sum_range_succ]; ring
  induction c, n using series.induct with
  | case1 c => rw [series]; simp
  | case2 c n h0 h ih =>
    rw [series, if_neg h0]; simp only [h, if_true, ih, two]
    conv_rhs => rw [show n = n / 2 * 2 + 1 by omega, sum_range_succ']
    simp [mul_sum, pow_succ', add_comm]
  | case3 c n h0 h ih => rw [series, if_neg h0]; simp only [h, if_false, ih, two]; congr 2; omega
theorem pows_eq : ∀ (t : Tens F) c x n, t.pows c x n = ∑ i ∈ range n, c ^ i * t.at (x + i)
  | .one, _, _, _ => by simp [Tens.pows, series_eq, Tens.at]
  | .last _, _, _, _ => by simp [Tens.pows, powers_eq, Tens.at]
  | .step L o a t b, c, x, n => by
    have run (x m) (h : L = 0 ∨ x % L + m ≤ L) : o.at (a + x / L) * t.pows c (b + x % L) m = ∑ i ∈ range m, c ^ i * (Tens.step L o a t b).at (x + i) := by
      rw [pows_eq t, mul_sum]
      exact sum_congr rfl fun i hi => by have := mem_range.1 hi; have := same_run (L := L) (x := x) (s := i) (by omega); rw [Tens.at, this.1, this.2, add_assoc]; ring
    simp only [Tens.pows]
    split; · simp [*]
    split; · exact run _ _ ‹_›
    have hL : 0 < L := by omega
    have := Nat.mod_lt x hL
    obtain ⟨h, q, e1, e2, e3, e4⟩ : ∃ h q, (L - x % L) % L = h ∧ (if x % L = 0 then a + x / L else a + x / L + 1) = a + q ∧ x + h = L * q ∧ x % L + h ≤ L := by
      have := Nat.div_add_mod x L
      by_cases g : x % L = 0
      · exact ⟨0, x / L, by simp [g], if_pos g, by omega, by omega⟩
      · exact ⟨L - x % L, x / L + 1, Nat.mod_eq_of_lt (by omega), if_neg g, by rw [mul_add]; omega, by omega⟩
    have full (j m) (hm : m ≤ L) := run (L * (q + j)) m (by simpa using .inr hm)
    simp only [Nat.mul_div_cancel_left _ hL, Nat.mul_mod_right, add_zero] at full
    rw [e1, e2, run _ _ (.inr e4), add_assoc a, full _ _ (Nat.mod_lt _ hL).le, show (if (n - h) / L = 0 then (0 : F) else _) = o.pows (power c L) (a + q) ((n - h) / L) * t.pows c b L by
      split <;> simp [*, pows_eq o], pows_eq o, sum_mul]
    conv_rhs => rw [show n = h + ((n - h) / L * L + (n - h) % L) by rw [Nat.div_add_mod']; omega, sum_range_add, sum_range_add, sum_grid]
    simp only [mul_assoc, add_assoc a, full _ _ le_rfl, power_eq, mul_add, mul_sum, ← add_assoc x, e3]
    congr 2 <;> (repeat refine sum_congr rfl fun _ _ => ?_) <;> ring_nf
theorem pair_eq (fuel) : ∀ (s : Tens F) x dx t y dy n, s.pair fuel x dx t y dy n = ∑ i ∈ range n, s.at (x + dx * i) * t.at (y + dy * i) := by
  induction fuel with
  | zero => intro s x dx t y dy n; cases s <;> cases t <;> simp [Tens.pair, slowly, sumFrom_zero, series_eq, sum_eq, dotA_eq, Tens.at]
  | succ fuel ih =>
    intro s x dx t y dy n
    cases s with
    | step L o a s b =>
      have runs := cuts_eq (L := L) (d := dx) (k := fun q r i m => o.at (a + q) * s.pair fuel (b + r) dx t (y + dy * i) dy m) (fun q r i => o.at (a + q) * s.at (b + r) * t.at (y + dy * i))
        (fun q r i m => by simp only [ih, mul_sum, mul_add, add_assoc, mul_assoc]) n x 0 n 0 le_rfl
      simp only [zero_add] at runs
      cases t with
      | step M p c u d =>
        simp only [Tens.pair]
        generalize Nat.lcm _ _ = P
        split_ifs with h
        rotate_left; exact runs; simp only [ih, mul_comm]
        obtain ⟨α, hα⟩ := Nat.dvd_of_mod_eq_zero h.2.2.2.1
        obtain ⟨β, hβ⟩ := Nat.dvd_of_mod_eq_zero h.2.2.2.2
        rw [hα, hβ, Nat.mul_div_cancel_left _ h.1, Nat.mul_div_cancel_left _ h.2.1,
          cuts_eq (fun q r i => s.at (b + r) * u.at (d + (y + dy * i) % M) * o.pair fuel (a + q) α p (c + (y + dy * i) / M) β (n / P)) (fun q r i m => ?_) _ _ _ _ _ le_rfl]
        · conv_rhs => rw [← Nat.div_add_mod' n P, sum_range_add, sum_range_mul, sum_comm]
          simp only [ih, zero_add, mul_sum, mul_comm (n / P), mul_add, add_assoc]
          refine congrArg (· + _) (sum_congr rfl fun w _ => sum_congr rfl fun j _ => ?_)
          have e (x dx L α : ℕ) (h : dx * P = L * α) : x + (dx * (P * j) + dx * w) = x + dx * w + L * (α * j) := by rw [← mul_assoc, h]; ring
          simp only [Tens.at, e _ _ _ _ hα, e _ _ _ _ hβ, Nat.add_mul_div_left _ _ h.1, Nat.add_mul_div_left _ _ h.2.1, Nat.add_mul_mod_self_left]; ring
        · rw [cuts_eq (fun q' r' i' => s.at (b + r + dx * i') * u.at (d + r') * o.pair fuel (a + q) α p (c + q') β (n / P)) (fun _ _ _ _ => by
            rw [ih s, sum_mul]; simp only [mul_add, add_assoc]) _ _ _ _ _ le_rfl]
          simp only [zero_add, mul_add, add_assoc]
      | _ => simp only [Tens.pair]; split; simp [ih, Tens.at]; exact runs
    | _ => cases t <;> simp [Tens.pair, series_eq, sum_eq, dotA_eq, ih, Tens.at, mul_comm]
theorem bitsVal_append (ds : List F) (j) : ∀ cs : List F, bitsVal (cs ++ ds) j = bitsVal cs (j / 2 ^ ds.length) * bitsVal ds j
  | [] => by simp [bitsVal]
  | c :: cs => by simp only [List.cons_append, bitsVal, bitsVal_append ds j cs, List.length_append, Nat.div_div_eq_div_mul, ← pow_add, add_comm, mul_assoc]
theorem eqTens_at : ∀ fuel (cs : List F) j, (eqTens fuel cs).at (j % 2 ^ cs.length) = bitsVal cs j
  | 0, _, _ => eqTable_get ..
  | fuel + 1, cs, j => by
    rw [eqTens]
    split; · exact eqTable_get ..
    have l1 : (cs.take (cs.length - 10)).length = cs.length - 10 := by simp
    have l2 : (cs.drop (cs.length - 10)).length = 10 := by simp; omega
    conv_rhs => rw [← cs.take_append_drop (cs.length - 10), bitsVal_append, ← eqTens_at fuel, ← eqTable_get, l1, l2]
    rw [show 2 ^ cs.length = 2 ^ 10 * 2 ^ (cs.length - 10) by rw [← pow_add]; congr 1; omega]
    simp only [Tens.at, zero_add, show 1024 = 2 ^ 10 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- The factor is 0 in all turns of these loops. -/
def Cur.Off (ns : List ℕ) (c : Cur F) : Prop := ∀ s ≤ (reach c.st ns).1, ∀ t ≤ (reach c.st ns).2, c.k.at (c.x + s) (c.y + t) = 0
theorem nest_off : ∀ (ns : List ℕ) {cs : List (Cur F)} {c}, c ∈ cs → c.Off ns → nest ns cs = 0
  | [], _, _, hc, h => List.prod_eq_zero (List.mem_map.2 ⟨_, hc, h 0 (Nat.zero_le _) 0 (Nat.zero_le _)⟩)
  | n :: ns, _, ⟨k, x, y, st⟩, hc, h => sum_eq_zero fun i hi => nest_off ns (List.mem_map_of_mem hc) fun s hs t ht => by
    have hi := Nat.le_of_lt_succ (mem_range.1 hi)
    cases st with
    | nil => simpa [Cur.at, Cur.dx, Cur.dy] using h s (by simpa [Cur.at, reach] using hs) t (by simpa [Cur.at, reach] using ht)
    | cons d st =>
      simp only [Cur.at, Cur.dx, Cur.dy, add_assoc]
      exact h _ (add_le_add (Nat.mul_le_mul_left _ hi) hs) _ (add_le_add (Nat.mul_le_mul_left _ hi) ht)
theorem meet_out {lo hi y ry d i : ℕ} {w} (hd : 0 < d) (h : i ∈ Ico w.1 w.2) (h' : i ∉ Ico (meet lo hi y ry d w).1 (meet lo hi y ry d w).2) : y + d * i + ry < lo ∨ hi ≤ y + d * i := by
  have a := ceil_le (a := lo) (y := y + ry) (i := i) hd
  have b := ceil_le (a := hi) (y := y) (i := i) hd
  simp only [meet, mem_Ico] at h h'; omega
theorem tie_off {b x rx y ry s t : ℕ} (h : y + ry < x >>> b <<< b ∨ ((x + rx) >>> b + 1) <<< b ≤ y) (hs : s ≤ rx) (ht : t ≤ ry) : (x + s) >>> b ≠ (y + t) >>> b := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at *
  have p : 0 < 2 ^ b := by positivity
  rw [← Nat.div_lt_iff_lt_mul p, ← Nat.le_div_iff_mul_le p] at h
  have m {u v} (h : u ≤ v) := Nat.div_le_div_right (c := 2 ^ b) h
  have := m (show y + t ≤ y + ry by omega); have := m (show x ≤ x + s by omega); have := m (show x + s ≤ x + rx by omega); have := m (show y ≤ y + t by omega)
  omega
theorem span_ok (ns) : ∀ (cs : List (Cur F)) w, Ico (span ns cs w).1 (span ns cs w).2 ⊆ Ico w.1 w.2 ∧
    ∀ i ∈ Ico w.1 w.2, i ∉ Ico (span ns cs w).1 (span ns cs w).2 → ∃ c ∈ cs, (c.at i).Off ns
  | [], _ => ⟨Subset.rfl, fun _ h h' => absurd h h'⟩
  | c :: cs, w => by
    rw [span]
    generalize hw : c.span ns w = w'
    have sub (lo hi y ry d) : Ico (meet lo hi y ry d w).1 (meet lo hi y ry d w).2 ⊆ Ico w.1 w.2 := Ico_subset_Ico (le_max_left ..) (min_le_left ..)
    have : Ico w'.1 w'.2 ⊆ Ico w.1 w.2 ∧ ∀ i ∈ Ico w.1 w.2, i ∉ Ico w'.1 w'.2 → (c.at i).Off ns := by
      subst hw; unfold Cur.span
      split <;> (try dsimp only) <;> (first | split_ifs with h1 h2 | skip) <;> first | exact ⟨Subset.rfl, fun _ h h' => absurd h h'⟩ | refine ⟨sub .., fun i h h' s hs t ht => ?_⟩
      all_goals rename_i hk; simp only [Cur.at, hk, Kind.at] at hs ht ⊢
      · rw [h1.1, zero_mul]; exact if_neg (tie_off (meet_out h1.2 h h') hs ht)
      · rw [h2.1, zero_mul]; exact if_neg (tie_off (meet_out h2.2 h h') ht hs).symm
      · have := meet_out h1.2.2 h h'
        rw [h1.1, zero_mul, show s = 0 by omega]; exact if_neg (by simp only [add_zero]; omega)
    have ih := span_ok ns cs w'
    refine ⟨ih.1.trans this.1, fun i h h' => ?_⟩
    by_cases g : i ∈ Ico w'.1 w'.2
    · obtain ⟨c, hc, h⟩ := ih.2 i g h'; exact ⟨c, .tail _ hc, h⟩
    · exact ⟨c, .head _, this.2 i h g⟩
/-- A loop may keep to its span. -/
theorem sum_span (ns n) (cs more : List (Cur F)) : ∑ i ∈ range n, nest ns ((more ++ cs).map (Cur.at i)) =
    ∑ i ∈ range ((span ns cs (0, n)).2 - (span ns cs (0, n)).1), nest ns ((more ++ cs).map (Cur.at ((span ns cs (0, n)).1 + i))) := by
  rw [← sum_Ico_eq_sum_range fun i => nest ns ((more ++ cs).map (Cur.at i)), range_eq_Ico]
  refine (sum_subset (span_ok ns cs (0, n)).1 fun i h h' => ?_).symm
  obtain ⟨c, hc, h⟩ := (span_ok ns cs (0, n)).2 i h h'
  exact nest_off ns (List.mem_map_of_mem (List.mem_append_right _ hc)) h
end KL.Run
