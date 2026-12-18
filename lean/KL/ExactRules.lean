-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ExactRules.lean: the rules of exact and late claims are sound. -/
import KL.BinRules
import KL.ExactUnder
set_option linter.unusedSectionVars false
namespace KL
open Finset Function RulesKit
variable {p : ℕ} [Big p] {G : Ground p} {σ : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {facts : List Fact}
theorem late_debts (q : Option ℕ) (cs : List Claim) (os : List Over) (given : Bounds) : Props.late q ⟨cs, os.map .over ++ given.debts⟩ = ⟨cs, os.map (.late q) ++ given.debts⟩ := by
  simp [Props.late, Bounds.debts, comp_def]
theorem shared_sound (q : Option ℕ) (r : Cross) : Sound G σ ρ now ((Exact.shared r).apply facts q) := by
  obtain ⟨F, _, half, -, iff⟩ := late_ring σ q
  have read (cs) (os : List Over) (given : Bounds) : (Props.late q ⟨cs, os.map .over ++ given.debts⟩).Holds G σ ρ now ↔
      (∀ c ∈ cs, c.Holds σ ρ now) ∧ (∀ o ∈ os, o.given.Hold σ → o.c.On (ints σ half) o.now) ∧ given.Hold σ := by
    simp only [late_debts, Props.Holds, List.forall_mem_append, hold_debts, List.forall_mem_map]
    simp only [Debt.Holds, Over.Late, iff]
  have give (os : List Over) (h : ∀ o ∈ os, o.given.Hold σ → o.c.On (ints σ half) o.now) : (Props.late q ⟨[], os.map .over⟩).Holds G σ ρ now := by
    simpa [Bounds.debts] using (read [] os []).2 ⟨nofun, h, nofun⟩
  have take (os : List Over) (h : (Props.late q ⟨[], os.map .over⟩).Holds G σ ρ now) := ((read [] os []).1 (by simpa [Bounds.debts] using h)).2.1
  intro needs gives h1 hn
  obtain ⟨kind, h2⟩ := Option.ite_none_right_eq_some.1 h1
  obtain ⟨⟨n, g⟩, h, ⟨⟩⟩ := Option.map_eq_some_iff.1 h2
  clear h1 h2
  cases r <;> try cases kind
  case steps back o beside xs =>
    obtain ⟨c, hc, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨h1, h2⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h'
    let o' := if c.terms = [] then [] else [{ o with c }]
    obtain ⟨a, b⟩ := List.forall_mem_append.1 (take ((if back then [o] else o') ++ beside) (by simpa [o', apply_ite (List.map Debt.over)] using hn))
    have key (g : o.given.Hold σ) := steps_hold (τ := ints σ half) (ρ := coinsAt _) (List.forall_mem_map.2 fun u hu =>
      (b u hu (fun q hq => g q ((h1 u hu).2 hq))).later fun _ _ e => e.trans_le (h1 u hu).1) hc
    suffices _ by simpa [o', apply_ite (List.map Debt.over)] using give (if back then o' else [o]) this
    cases back
    · refine List.forall_mem_singleton.2 fun g => (key g).1 ?_
      by_cases e : c.terms = []
      · obtain ⟨ks, ts⟩ := c; cases e; exact holds_nil ks
      · exact a { o with c } (by simp [o', e]) g
    · intro d hd
      obtain rfl : d = { o with c } := by simp [o'] at hd; exact hd.2
      exact fun g => (key g).2 (h2 rfl) (a o (by simp) g)
  case merge back o b k =>
    obtain ⟨c, hc, h'⟩ := Option.map_eq_some_iff.1 h
    have := merge_sound (σ := ints σ half) (ρ := coinsAt (ints σ half)) hc
    cases back <;> cases h'
    · have a := take [_] hn _ (.head _)
      exact give [_, _] (List.forall_mem_cons.2 ⟨fun g => (this.1 (a g)).1, List.forall_mem_singleton.2 fun g => (this.1 (a g)).2⟩)
    · have a := take [_, _] hn
      exact give [_] (List.forall_mem_singleton.2 fun g => this.2 ⟨a _ (.head _) g, a _ (.tail _ (.head _)) g⟩)
  case assume o given n =>
    obtain ⟨h', ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨-, a, b⟩ := (read [] [_] _).1 hn
    refine give [_] (List.forall_mem_singleton.2 fun g => (a _ (.head _) (fun u hu => ?_)).later h')
    by_cases e : u ∈ o.given
    exacts [g u e, b u (List.mem_filter.2 ⟨hu, decide_eq_true e⟩)]
  case coinIs k v =>
    cases h
    exact give [_] (List.forall_mem_singleton.2 fun _ => holds_equal.2 fun e _ r hr => by simp [hr k (Nat.lt_succ_self _), coinsAt, leaf])
  case lift ts given more =>
    obtain ⟨h', ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
    obtain ⟨a, -, b⟩ := (read _ [] _).1 hn
    refine give [_] (List.forall_mem_singleton.2 fun g e he r _ => ?_)
    rw [cube_nil, sumT_reid, ints_ints]
    exact lift_core h' (List.forall_mem_append.2 ⟨g, b⟩) (a _ (.head _)) r he
theorem sum_digits (n : ℤ) (w : ℕ) : ∀ k, ∑ j ∈ range k, n / 2 ^ (w * j) % 2 ^ w * 2 ^ (w * j) = n % 2 ^ (w * k)
  | 0 => by simp
  | k + 1 => by
    rw [sum_range_succ, sum_digits n w k, mul_add_one, pow_add, Int.emod_def, Int.emod_def, Int.emod_def, ← Int.ediv_ediv_of_nonneg (by positivity)]; ring
theorem digit_within (n : ℤ) (w k signed j) : -digitOff w signed ≤ digitOf n w k signed j ∧ digitOf n w k signed j ≤ 2 ^ w - 1 - digitOff w signed := by
  have a := Int.emod_nonneg ((n + digitBase w k signed) / 2 ^ (w * j)) (show (2 : ℤ) ^ w ≠ 0 by positivity)
  have b := Int.emod_lt_of_pos ((n + digitBase w k signed) / 2 ^ (w * j)) (show (0 : ℤ) < 2 ^ w by positivity)
  unfold digitOf; omega
theorem digits_sum {n : ℤ} {w k signed} (lo : -digitBase w k signed ≤ n) (hi : n < 2 ^ (w * k) - digitBase w k signed) : ∑ j ∈ range k, digitOf n w k signed j * 2 ^ (w * j) = n := by
  simp only [digitOf, sub_mul, sum_sub_distrib, sum_digits]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; exact add_sub_cancel_right _ _
theorem digits_core (hf : ∀ f ∈ facts, f.Says G σ ρ) {id params body shift w j signed} (h1 : .is id (.digits params body shift w (j.top + 1) signed) ∈ facts) (hw : w ≤ 126) (hj : j ∉ params)
    (h2 : closedIn 0 params [] body) : (Debt.within id (tops (params ++ [j])) (-digitOff w signed) (2 ^ w - 1 - digitOff w signed)).Holds G σ ∧ ∀ q, (∀ e, Ok e → ∃ n : ℤ, -digitBase w (j.top + 1) signed ≤ n ∧
      n < 2 ^ (w * (j.top + 1)) - digitBase w (j.top + 1) signed ∧ sumT (ints σ (2⁻¹ : ℚ)) e body 0 * 2 ^ shift = n) → Claim.Late σ q 0 ⟨[], spelledBy id params body shift w j⟩ := by
  have := Big.low (p := p)
  refine ⟨fun l hl => ?_, fun q span => ?_⟩
  · rw [show σ id = _ from hf _ h1, Ghost.val, clip_inside (by simpa [Ghost.shape, tops] using hl)]
    exact ⟨_, (digit_within ..).1, (digit_within ..).2, rfl⟩
  · have plain : names (spelledBy id params body shift w j) = [] := by
      simpa [spelledBy, names, Head.names, leaf, List.flatMap_map] using closed_plain h2
    refine late_down rfl plain ((on_plain rfl plain).2 fun e he => ?_) q
    obtain ⟨n, lo, hi, val⟩ := span e he
    unfold spelledBy
    have off : 0 ≤ digitOff w signed ∧ digitOff w signed ≤ 2 ^ 126 := by
      unfold digitOff; split
      exacts [⟨by positivity, pow_le_pow_right₀ one_le_two (by omega)⟩, by omega]
    have wide : (2 : ℤ) ^ w ≤ 2 ^ 126 := pow_le_pow_right₀ one_le_two hw
    have rest : sumT (ints σ (2⁻¹ : ℚ)) e (body.map fun t => { t with coef := -2 ^ shift * t.coef }) 0 = -n := by
      rw [← val, mul_comm, ← neg_mul, sumT, sumT, ← List.sum_map_mul_left, List.map_map]
      exact congrArg _ (List.map_congr_left fun t _ => by simp [Term.val, mul_assoc])
    rw [sumT_cons, rest, val_bound, Int.cast_one, one_mul, add_neg_eq_zero, ← digits_sum lo hi, Int.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    have := digit_within n w (j.top + 1) signed i
    rw [prodF_cons, val_leaf, ints_int, List.map_append, map_update hj, show σ id = _ from hf _ h1, Ghost.val, List.map_singleton, update_self,
      clip_inside (by exact List.rel_append (In.env he _) (.cons (Nat.le_of_lt_succ (mem_range.1 hi)) .nil)), List.dropLast_concat, List.getLastD_concat, bodyVal_congr h2 (fun _ _ => rfl) (ρ' := 0) nofun, bodyVal_env h2.2 he, cube_nil, val,
      Int.floor_intCast, least_cast (by omega) (by omega)]
    simp [ints, Aff.val, Aff.scale, var]
theorem names_reid (r : ℕ → ℕ) (ts : List Term) : names (ts.map (Term.reid r)) = names ts := by
  simp only [names, List.flatMap_map, Term.reid]
  congr; funext t; congr; funext f; cases f.1 <;> rfl
theorem Exact.sound (hf : ∀ f ∈ facts, f.Says G σ ρ) (q : Option ℕ) (r : Exact) : Sound G σ ρ now (r.apply facts q) := by
  have := Big.low (p := p)
  cases r
  case shared r => exact shared_sound q r
  case nought => exact nought_sound
  case residueTop => exact residueTop_sound hf
  case cleared => exact cleared_sound hf
  case byUnder => exact byUnder_sound hf
  case underIs => exact underIs_sound hf
  case inverts => exact inverts_sound hf
  case lives => exact fun _ _ h => let ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; let ⟨a, h⟩ := Option.ite_none_right_eq_some.1 h; livesBy_sound hf (hf _ a).1 _ _ h
  case gate => exact gating_sound
  case strictly => exact strictly_sound hf
  case loosely => exact loosely_sound hf
  case squares => exact squares_sound
  case restate => exact restate_sound
  case chartBits => exact chartBits_sound hf
  case settled o => exact sound_when fun ⟨x, e, h⟩ hn => by cases e; exact ⟨nofun, List.forall_mem_singleton.2 fun g => hf _ h.2 (hf _ h.1).1 (hn.2 _ (.head _) g)⟩
  case byPrime given defs all L =>
    refine sound_when fun ⟨x, e, h⟩ ⟨_, hn⟩ => ?_
    cases e
    simp only [List.forall_mem_append, List.forall_mem_map, hold_debts] at hn
    exact ⟨nofun, List.forall_mem_map.2 fun c m _ => (hf _ h).2 hn.2.2 (fun d m => hn.2.1 d m nofun) (fun d m => hn.1 d m nofun) c m⟩
  case down o => exact sound_when fun h hn => ⟨nofun, List.forall_mem_singleton.2 fun g => late_down h.1 h.2 (hn.2 _ (.head _) g) q⟩
  case lower ts =>
    refine sound_when fun h hn => ⟨List.forall_mem_singleton.2 (Claim.holds_coins (ρ := 0) (now := 0) nofun ((Claim.holds_closed (by simp [h])).2 fun e he => ?_)), nofun⟩
    have zero := (on_plain rfl ((names_reid _ _).trans h)).1 (hn.2 _ (.head _) nofun) e he
    rw [sumT_reid, ints_ints] at zero
    obtain ⟨n, a, b⟩ := tied_whole.terms (e := e) (σ := fun i l => ((σ i l).valMinAbs : ℚ)) (σ' := σ) (ρ := 0) (ρ' := 0) (fun i l => ⟨_, rfl, (ZMod.coe_valMinAbs _).symm⟩)
      (fun _ _ => tied_whole.zero) ts
    rw [cube_nil, b, Int.cast_eq_zero.1 (a.symm.trans zero), Int.cast_zero]
  case residueIs id params body n =>
    have small {a : ZMod p} (b : ZMod (oddPart a)) : b.val < 2 ^ 126 := (@ZMod.val_lt _ ⟨Nat.succ_ne_zero _⟩ b).trans (oddPart_odd a).2
    refine sound_when fun ⟨⟨x, e, h1⟩, h2⟩ _ => ⟨nofun, List.forall_mem_cons.2 ⟨fun _ => ?_, List.forall_mem_singleton.2 fun l hl => ?_⟩⟩
    · cases e
      refine holds_equal.2 fun e he r hr => ?_
      rw [val_leaf, residues, ints_int, show σ id = _ from hf _ h1, Ghost.val, Ghost.shape, clip_inside (In.env he _), ← Int.cast_natCast (R := ZMod p),
        least_cast (by omega) (by exact_mod_cast (small _).le), Int.cast_natCast, @ZMod.natCast_zmod_val (oddPart _) ⟨Nat.succ_ne_zero _⟩, bodyVal_congr h2 (fun _ _ => rfl) hr, bodyVal_env h2.2 he]; rfl
    · rw [show σ id = _ from hf _ h1, Ghost.val, Ghost.shape, clip_inside hl]
      exact ⟨_, Int.natCast_nonneg _, Int.le_sub_one_of_lt (by exact_mod_cast small _), (Int.cast_natCast _).symm⟩
  case digitsAre =>
    exact sound_when fun ⟨h1, hw, hj, h2, span⟩ _ => ⟨nofun, List.forall_mem_cons.2 ⟨fun g => (digits_core hf h1 hw hj h2).2 q fun e => spanned_int g (List.forall_mem_nil _) span,
      List.forall_mem_singleton.2 (digits_core hf h1 hw hj h2).1⟩⟩
  case digitsIn id params x g w j signed =>
    refine sound_when fun ⟨h1, hw, hj, h2, span, lo, hi⟩ h => ⟨nofun, List.forall_mem_cons.2 ⟨fun _ => (digits_core hf h1 hw hj h2).2 q fun e he => ?_, List.forall_mem_singleton.2 (digits_core hf h1 hw hj h2).1⟩⟩
    obtain ⟨n, a, b, val⟩ := whole_in span (h.2 _ (.head _) e he) he
    exact ⟨n, lo.trans a, b.trans_lt hi, val⟩
  case reached => exact reached_sound
  case rangedPick => exact rangedPick_sound hf
  case carried => exact carried_sound hf
  case quotientIs id body n R =>
    rcases q with _ | x
    · nofun
    refine sound_when fun ⟨h1, h2, span, lo, hi⟩ h => ?_
    obtain ⟨N, a, b, val⟩ := whole_in span (h.2 _ (.tail _ (.head _)) _ ok_zero) ok_zero
    simp only [pow_zero, mul_one] at a b val
    have two := half_two (oddPart_odd (σ x [0])).1
    have dvd : (oddPart (σ x [0]) : ℤ) ∣ N := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← (dyadic_terms two body).at two (s := 0) (by simpa using val), pow_zero, mul_one]
      exact h.2 _ (.head _) nofun _ ok_zero 0 nofun
    have small := abs_le.1 ((Int.abs_ediv_le_abs N (oddPart (σ x [0]))).trans (abs_le.2 ⟨a, b⟩))
    have K : limbed (σ id) [] n = N / oddPart (σ x [0]) := by
      rw [← digits_sum (n := N / _) (w := 64) (k := n) (signed := true) (by omega) (by omega)]
      refine sum_congr rfl fun i hi => ?_
      have := digit_within (N / oddPart (σ x [0])) 64 n true i
      have off : digitOff 64 true = 2 ^ 63 := rfl
      rw [show σ id = _ from hf _ h1, Ghost.val, clip_inside (by exact .cons (Nat.le_sub_one_of_lt (mem_range.1 hi)) .nil), val, Int.floor_intCast, List.nil_append, List.headD_cons, least_cast (by omega) (by omega)]
    refine ⟨nofun, List.forall_mem_cons.2 ⟨(holds_exactly (by simpa [names_cons, longAt, Head.names] using closed_plain h2)).2 fun e he => ?_, List.forall_mem_singleton.2 fun e he => ?_⟩⟩
    · rw [sumT_cons, sumT_congr (e' := fun _ => 0) _ (fun _ _ => rfl) (fun _ _ => rfl) fun t m v y => absurd (h2.2 t m y) List.not_mem_nil, val, Term.val_flat, prodF_cons, prodF_cons, long_val, List.map_nil, K]
      simp only [Head.val, ints, view_at x (show 1 < 8 by decide), List.map_cons, List.map_nil, val_num, prodF_nil]
      rw [← Int.mul_ediv_cancel' dvd, Int.mul_ediv_cancel_left _ (by have := (oddPart_odd (σ x [0])).1; omega)]; push_cast; ring
    · simp only [Extent.Met, sumT_cons, sumT_nil, val_one, long_val, List.map_nil, K, true_and, ← le_iff_lt_or_eq, pow_zero, mul_one, add_zero, Int.cast_one, one_mul, Int.cast_le]
      exact small
  case longIs d =>
    refine sound_when fun ⟨h1, h2, span⟩ _ => ⟨nofun, List.forall_mem_singleton.2 fun _ => ?_⟩
    have plain : names d.claim.terms = [] := by simpa [Let.claim, equal, names_cons, one, longAt, Head.names] using spanned_plain span
    refine late_down rfl plain ((on_plain rfl plain).2 fun e he => ?_) q
    obtain ⟨n, lo, hi, val⟩ := spanned_int (σ := σ) (List.forall_mem_nil _) (List.forall_mem_nil _) (ρ := 0) span he
    rw [Let.claim, sumT_equal, long_val, sub_eq_zero, inv_pow, mul_inv_eq_iff_eq_mul₀ (by positivity), val, ← digits_sum lo hi, map_val_var]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    have := digit_within n 64 d.n true i
    have off : digitOff 64 true = 2 ^ 63 := rfl
    rw [show σ d.id = _ from hf _ h1, Ghost.val, clip_inside (by exact List.rel_append (In.env he _) (.cons (Nat.le_sub_one_of_lt (mem_range.1 hi)) .nil)), List.dropLast_concat, List.getLastD_concat,
      bodyVal_congr h2 (fun _ _ => rfl) (ρ' := 0) nofun, bodyVal_env h2.2 he, cube_nil, val, Int.floor_intCast, least_cast (by omega) (by omega)]
  case alike a b as bs =>
    obtain ⟨F, _, half, -, iff⟩ := late_ring σ q
    refine sound_some fun h => ⟨nofun, List.forall_mem_singleton.2 fun _ => (iff _ _).2 (holds_equal.2 fun e he r _ => ?_)⟩
    have := holds_equal.1 (h.1 _ (.head _)) e he ρ (.refl _ _)
    simp [ints_int] at this ⊢
    rw [this]
  case limbs id as g j =>
    obtain ⟨F, _, half, -, iff⟩ := late_ring σ q
    refine sound_when fun h _ => ⟨nofun, List.forall_mem_singleton.2 fun _ => (iff _ _).2 (holds_equal.2 fun e he r _ => ?_)⟩
    rw [long_val, limbed, Int.cast_sum, sum_mul, sumT_cons, sumT_nil, add_zero, Term.val, Int.cast_one, one_mul, sumOver_cons]
    refine sum_congr rfl fun i _ => ?_
    simp [ints, List.map_congr_left (f := Aff.val _) fun a m => Aff.val_update a (h a m) i, mul_assoc]
  case halves a b =>
    obtain ⟨F, _, half, two, iff⟩ := late_ring σ q
    refine sound_some fun _ => ⟨nofun, List.forall_mem_singleton.2 fun _ => (iff _ _).2 fun e _ r _ => ?_⟩
    have : 2 ^ b * half ^ (a + b) = half ^ a := by rw [pow_add, mul_left_comm, ← mul_pow, mul_comm 2, two, one_pow, mul_one]
    split <;> simp_all [ints]
  case powers a =>
    obtain ⟨F, _, half, two, iff⟩ := late_ring σ q
    refine sound_some fun _ => ⟨nofun, List.forall_mem_map.2 fun c hc _ => (iff _ _).2 fun e _ r _ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [ints, equal, ← mul_pow, two, mul_comm 2 half]
  case vanishes =>
    rcases q with _ | x
    · nofun
    exact sound_some fun _ => ⟨nofun, List.forall_mem_singleton.2 fun _ e _ r _ => by simp [zero, residues, ints, view_at x (show 1 < 8 by decide)]⟩
end KL
