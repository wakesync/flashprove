-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/More.lean: check sums fit; bits that spell a number are its bits. -/
import KL.Rules3
import KL.Draws
set_option linter.unusedSectionVars false
namespace KL.RulesKit
open Finset Function
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {book : Book} {facts : List Fact}

theorem _root_.KL.matrix_narrow (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) (x kind shape B l) : sizes ((Made.matrix kind shape B).val gen x) (shape.headD 0 + 1) l ≤ B := by
  simp only [Made.val]
  by_cases h : sizes (gen kind x) (shape.headD 0 + 1) l ≤ B
  · refine le_trans (sum_le_sum fun i _ => ?_) h
    simp only [clip, List.tail_cons, if_pos h]
    split <;> simp
  · refine le_trans (sum_eq_zero fun i _ => ?_).le B.zero_le
    simp only [clip, List.tail_cons, if_neg h]; simp
theorem fits_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {x K y q o rows lo hi R B} : Sound G σ ρ now ((Rule.fits x K y q o rows lo hi R B).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4⟩ => by
    props
    rw [holds_sums h4]
    intro hy hx l hl
    obtain _ | @⟨t, _, l, _, ht, hl⟩ := hl
    choose! n a b c using hx
    have ins i (hi : i ∈ range (q.top + 1)) : In (i :: l) (tops (q :: rows)) := .cons (Nat.le_of_lt_succ (mem_range.1 hi)) hl
    have : |∑ i ∈ range (q.top + 1), n (i :: l) * (σ K [i, t]).valMinAbs| ≤ R * B := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => ?_).trans ((mul_sum ..).ge.trans
        (mul_le_mul_of_nonneg_left ((Nat.cast_sum ..).ge.trans (Nat.cast_le.2 (hf _ h1 [t]))) R.cast_nonneg)))
      rw [abs_mul, Int.natCast_natAbs]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨h2.trans (a _ (ins i hi)), (b _ (ins i hi)).trans h3⟩) (abs_nonneg _)
    refine ⟨_, (abs_le.1 this).1, (abs_le.1 this).2, ?_⟩
    rw [hy t (Nat.lt_succ_of_le ht) l hl, Int.cast_sum]
    exact sum_congr rfl fun i hi => by rw [c _ (ins i hi), Int.cast_mul, ZMod.coe_valMinAbs]
theorem withinBits_sound {a vs} : Sound G σ ρ now ((Rule.withinBits a vs).apply book facts) :=
  sound_some <| by
    props
    refine fun h => holds_bits.2 fun e he => ?_
    obtain ⟨n, h1, h2, h3⟩ := h _ (In.env he vs)
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals simp [h3]
/-- Bits that spell x are the bits of x. -/
theorem spelled_val {w : ℕ} (hw : w ≤ 127) {c : ℕ → ZMod p} (hc : ∀ k < w, c k = 0 ∨ c k = 1) {x : ZMod p} (h : x = ((List.range w).map fun k => 2 ^ k * c k).sum) :
    x.val < 2 ^ w ∧ ∀ k < w, c k = if x.val.testBit k then 1 else 0 := by
  let n := Nat.ofBits fun k : Fin w => decide (c k = 1)
  have lt : n < 2 ^ w := Nat.ofBits_lt_two_pow _
  have bit k (hk : k < w) : c k = if n.testBit k then 1 else 0 := by
    rw [Nat.testBit_ofBits_lt _ _ hk]; rcases hc k hk with h | h <;> simp [h]
  have h7 := Nat.pow_le_pow_right (show 2 > 0 by omega) hw
  have := Big.low (p := p)
  have : x.val = n := by
    rw [← ZMod.val_cast_of_lt (show n < p by omega), h, ← Nat.mod_eq_of_lt lt, ← sum_bits, Nat.cast_list_sum, List.map_map]
    exact congrArg _ (congrArg _ (List.map_congr_left fun k hk => by simp [bit k (List.mem_range.1 hk)]))
  exact this ▸ ⟨lt, bit⟩
theorem bitsAt_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {b a shape args C cs i M} : Sound G σ ρ now ((Rule.bitsAt b a shape args C cs i M).apply book facts) :=
  sound_when fun ⟨h1, h2, h3, h4⟩ => by
    props
    refine fun bits spell => holds_equal.2 fun e he r hr => ?_
    obtain ⟨e', he', hi, pick⟩ : ∃ e', Ok e' ∧ e' i = e i ∧ ∀ f : Factor, Term.val σ r e (M.elim (one f) fun q => ⟨1, [q.2.2], [leaf q.1 [q.2.1, q.2.2], f]⟩) =
        f.1.val σ r (f.2.map (Aff.val e')) := by
      obtain _ | ⟨M, d, q⟩ := M
      · exact ⟨e, he, rfl, by simp⟩
      · obtain ⟨h5, h6, h7⟩ := h4 _ rfl
        obtain ⟨j, hj, h⟩ := hf _ h5 _ (he.lt d)
        exact ⟨_, he.update (Nat.le_of_lt_succ hj), update_of_ne h7 _ _, fun f => by simp [val_bound, update_of_ne h6, h, hj]⟩
    have := (spelled_val (c := fun k => σ C (cs.map (Aff.val (update e i k)))) (x := σ a (args.map (Aff.val e'))) h2 (fun k hk => ?_) ?_).2 _ (he.lt i)
    · rw [sumT_cons, pick, sumT_nil, add_zero, Head.val_leaf, Head.val_leaf, show σ b = _ from hf _ h1, binaryF, List.map_cons, val_var, hi, Nat.add_sub_cancel,
        clip_inside (.cons (he i) (inShape_val h3 he'))]
      simpa using this
    · simpa [add_neg_eq_zero, mul_left_eq_self₀, or_comm] using bits _ (he.update (Nat.le_of_lt_succ hk)) r hr
    · have := spell e he r hr
      rw [cube_nil, sumT_cons, pick, add_eq_zero_iff_eq_neg, sumT, List.sum_neg, List.map_map, List.map_map] at this
      refine this.trans (congrArg _ (List.map_congr_left fun k _ => ?_))
      simp [comp_def, Aff.val_sub, val_update_var]
theorem flat_onto {shape : List ℕ} {i : ℕ} (h : i < volume shape) : ∃ l, In l shape ∧ flat shape l = i := by
  induction shape generalizing i with
  | nil => exact ⟨[], .nil, by simpa [flat, eq_comm] using h⟩
  | cons n ns ih =>
    obtain ⟨l, hl, e⟩ := ih (Nat.mod_lt i (volume_pos ns))
    exact ⟨i / volume ns :: l, .cons (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by simpa [mul_comm] using h))) hl, by rw [flat, e, Nat.div_add_mod']⟩
theorem all_flat {groups : List (List Var)} (h : groups.flatten.Nodup) {l} (hl : In l (groups.map fun g => volume (tops g) - 1)) :
    ∃ e, Ok e ∧ (groups.map radix).map (Aff.val e) = l := by
  induction groups generalizing l with
  | nil => exact ⟨_, ok_zero, by cases hl; rfl⟩
  | cons g gs ih =>
    obtain _ | @⟨i, _, l, _, hi, hl⟩ := hl
    rw [List.flatten_cons, List.nodup_append] at h
    obtain ⟨e, he, rfl⟩ := ih h.2.1 hl
    obtain ⟨k, hk, rfl⟩ := flat_onto (shape := tops g) (i := i) (by have := volume_pos (tops g); dsimp only at hi; omega)
    obtain ⟨e', he', rfl, same⟩ := In.exists_env h.1 hk he
    refine ⟨e', he', congrArg₂ _ (val_radix ..) (List.map_congr_left fun a ha => a.congr fun v hv => same v fun x => ?_)⟩
    obtain ⟨g', hg, rfl⟩ := List.mem_map.1 ha
    exact h.2.2 v x v (List.mem_flatten.2 ⟨g', hg, by simpa using hv⟩) rfl
theorem withinFlat_sound {a vs ts bounds lo hi} : Sound G σ ρ now ((Rule.withinFlat a vs ts bounds lo hi).apply book facts) := by
  rw [Rule.apply]
  cases h : ts.mapM (Term.span bounds) with
  | none => exact fun _ _ h => by cases h
  | some ss =>
    refine sound_when fun ⟨h1, h2, h3⟩ => ?_
    simp only [Props.Holds, List.forall_mem_map]
    props
    intro ha hb l hl
    obtain ⟨e, he, rfl⟩ := all_flat h1 hl
    obtain ⟨n, h4, h5, h6⟩ := has_terms (ρ := ρ) hb h he
    exact ⟨n, h2.trans h4, h5.trans h3, (holds_equal.1 ha e he ρ (.refl _ _)).trans h6⟩
theorem _root_.KL.groups_grouped (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {n m count : ℕ} (h : (Made.groups n m).fits count) (x) :
    ∀ s < m, ∀ i, (Made.groups n m).val gen x [s, i] ≠ 0 → s * n / m ≤ i ∧ i < (s + 1) * n / m := fun s hs i ne => by
  obtain ⟨h0, h, -⟩ := of_decide_eq_true h
  have h1 := group_room h0 h s
  have h2 := Nat.mod_lt (x s) (Nat.sub_pos_of_lt h1)
  obtain rfl : i = groupPlace n m x s := by simpa [groups_val gen h0 h hs] using ne
  unfold groupPlace; omega
theorem runs_sound (hf : ∀ f ∈ facts, f.Says G σ ρ) {M j i j' a} : Sound G σ ρ now ((Rule.runs M j i j' a).apply book facts) :=
  sound_when fun h _ => by
    props
    refine holds_equal.2 fun e he r _ => ?_
    by_cases same : e j = e j'
    · simp [same]
    · suffices σ M [(radix [j, i]).val e, (radix [j', a]).val e] = 0 by simpa [same]
      refine by_contra fun ne => same ?_
      have := hf _ h _ (by simpa using radix_lt he [j, i]) _ ne
      simp only [mul_left_comm _ (j.top + 1), Nat.mul_div_mul_left _ _ j.top.succ_pos, val_radix_cons, val_radix_nil, tops_cons, tops_nil, volume_cons, volume_nil,
        mul_one, one_mul, add_zero] at this
      have hi := he i
      have h1 := ((Nat.le_div_iff_mul_le i.top.succ_pos).2 (show (a.top + 1) * e j * (i.top + 1) ≤ _ by nlinarith [Nat.zero_le (e i * (a.top + 1))])).trans this.1
      have h2 := this.2.trans_le (Nat.div_le_of_le_mul (show _ ≤ (i.top + 1) * ((a.top + 1) * (e j + 1)) by nlinarith [Nat.mul_le_mul_right (a.top + 1) hi]))
      have ha := he a
      have := Nat.lt_of_mul_lt_mul_left (show (a.top + 1) * e j < (a.top + 1) * (e j' + 1) by nlinarith)
      have := Nat.lt_of_mul_lt_mul_left (show (a.top + 1) * e j' < (a.top + 1) * (e j + 1) by omega)
      omega
end KL.RulesKit
