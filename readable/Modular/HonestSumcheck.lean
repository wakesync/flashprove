-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest sum-check. -/
import Modular.HonestSumcheckTrace
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod.Sumcheck
open KL Finset Function
attribute [local irreducible] prime
variable [Setting] {A : Aim} {g : Degrees} {ss : List Summand.V} {ξ : SecretV} {bits k : ℕ} {risk : ℚ≥0} {s : State} {L : Ledger}

theorem sent_coefs {d} {f : F → F} (h : Shallow d f) (pos : 0 < d) (x) : ∑ i ∈ range d, sentAt x i * coefsOf d f (exponent i) = f x - x * (f 0 + f 1) := by
  have poly : ∃ a : ℕ → F, ∀ x, f x = ∑ i ∈ range (d + 1), a i * x ^ i := let ⟨P, le, e⟩ := h
    ⟨P.coeff, fun x => by rw [e, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le le)]⟩
  rw [coefsOf, dif_pos poly]
  have e := poly.choose_spec; generalize poly.choose = a at e ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  simp only [e, sum_range_succ', sentAt, exponent, sub_mul, sum_sub_distrib]
  simp [mul_add, mul_sum, mul_comm (a _)]; ring
theorem upTo_honest {n d H ρ c} {eps : F} (low : Low n d H) (pos : ∀ a < n, 0 < d a) (h : ∀ a < n, ∀ i < d a,
    c a i = eps * coefsOf (d a) (fun x => part n H (a + 1) (update (upToRound a ρ) a x)) (exponent i)) :
    ∀ a ≤ n, upTo d ρ 0 c a = eps * (part n H a ρ - cubeOf n H * ∏ b ∈ range a, ρ b)
  | 0, _ => by simp [upTo, part_zero]
  | a + 1, le => by
    rw [upTo, upTo_honest low pos h a (by omega), sum_congr rfl fun i m => by rw [h a le i (mem_range.1 m), mul_left_comm], ← mul_sum,
      sent_coefs (shallow_part low le) (pos a le), ← part_succ le, prod_range_succ, part_congr (ρ := upToRound a ρ) (ρ' := ρ) fun b m => if_pos m,
      part_congr (ρ := update _ _ _) (ρ' := ρ) fun b m => by rw [update_apply]; split; exacts [by subst_vars; rfl, if_pos (by omega)]]
    ring
theorem padded_at (m : Mind) (h ρ) {n i} (lt : n < ss.length) (yes : Summand.masked.V ss[n]!) (l : i < ss[n]!.unknown.length) :
    m.padded g ss (some ξ) h ρ (padsOf.V (ss.take n) + i) = m.factors n i h ρ +
      (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * maskAt (some ξ) (m.meanings h) (g.masks + (padsOf.V (ss.take n) + i)) := by
  rw [Mind.padded, sum_eq_single_of_mem n (mem_filter.2 ⟨mem_range.2 lt, yes⟩) fun k a ne => sum_eq_zero fun j b => if_neg fun e => ?_]
  · simp only [add_right_inj, sum_ite_eq, mem_range, l, if_true]
  have := mem_range.1 b
  rcases lt_or_gt_of_ne ne with o | o
  · have := pads_le (mem_range.1 (mem_filter.1 a).1) (mem_filter.1 a).2 o; omega
  · have := pads_le lt yes o; omega
theorem unit_pad [Large] {c : CoinV} (h : c.size = 1 ∧ c.Drawn) : c.val 0 ^ 2 - c.val 0 ≠ 0 := by
  have := Large.large.2; have lt : 0 < c.size := by omega
  rw [sq, ← mul_sub_one]; refine mul_ne_zero (h.2.ne lt) ?_
  rw [h.2]; simp only [lt, if_true]; rw [← Nat.cast_pred (by unfold lateCoin; omega), Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by unfold lateCoin; omega) (by unfold lateCoin; omega)
/-- All of these keys are spent. -/
def Talked (L L' : Ledger) (k n : ℕ) : Prop := L'.Calm ∧ Talk L L' (· ∈ Ico k (k + n))

variable (fine : s.Fine) (linearM : ∀ m ∈ (some ξ), IsLinearMap F m.entry) (calm : L.Calm)
include fine linearM calm
/-- **Any polynomial**: the claim loses the sum over the cube, but for the value at the point. -/
theorem hp_sumcheck (within : ∀ x ∈ ss, x.Within g.rounds) (covered : Covered g ss ξ k L) :
    hp A (sumcheck.V g ss (some ξ) bits 0 risk) s L fun out s' L' => let ρ := pointOf out.point
      ∃ eps, Ended g ss 0 eps out ∧ (∃ δ, Gains (s.scale (gain g eps out)) s' δ) ∧ Talked L L' k (g.masks + padsOf.V ss) ∧ ∀ h, L'.good h →
        Low g.rounds g.at' ((minds L).summed g ss (some ξ) h) → ∀ μ : Meanings, μ ξ.key = (minds L).secret ξ.key h →
          s'.worth μ + eps * (minds L).summand h ρ + ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!),
            ∑ i ∈ range ss[n]!.unknown.length, out.left[n]!.coefs[i]! * (minds L).factors n i h ρ =
          gain g eps out * (s.worth μ + cubeOf g.rounds ((minds L).summed g ss (some ξ) h)) := by
  let _ := A.judge
  refine hp_spend_last (hp_mono (hp_trace covered fine linearM within calm.going) ?_)
  rintro out s' (L' : Ledger) ⟨eps, ended, ⟨pos, some', ok⟩, talk, mu, v, gains, a₁, a₂, a₃⟩
  set ρ := pointOf out.point
  have all : Follows L (L'.spend (· ∈ Ico k (k + (g.masks + padsOf.V ss)))) _ := (talk.1.mono (by
    rintro _ ⟨b, -, i, y, rfl⟩; simpa using y.lt ok)).trans (.spend talk.1.going)
  refine ⟨_, eps, ended, ⟨_, gains⟩, ⟨all.calm calm fun j m h h' e => ?_, all, talk.2⟩, fun h p low μ same => ?_⟩
  · have e₀ := all.near h h' e; have mask t lt := (covered.pool t lt).1
    have pads u (lt : u < padsOf.V ss) : maskAt (some ξ) ((minds L).meanings h) (g.masks + u) = maskAt (some ξ) ((minds L).meanings h') (g.masks + u) := by
      obtain c | ⟨_, c⟩ := (a₂ u lt).2 h h' e.spend
      · rwa [maskOf, if_pos (by omega), ← mask _ (by omega), ← mask _ (by omega)] at c
      have lt : g.rounds - 1 < out.point.length := by have := ended.point.1; omega
      exact sub_eq_zero.1 ((mul_eq_zero.1 ((covered.padded e₀ ρ u).symm.trans (sub_eq_zero.2 c))).resolve_left
        (pointOf_at lt ▸ unit_pad (ended.point.2 _ (List.getElem_mem lt)) :))
    have rest t (lt : t < g.masks + padsOf.V ss) : maskAt (some ξ) ((minds L).meanings h) t = maskAt (some ξ) ((minds L).meanings h') t ∨ ∃ b n ρ, Entry g b n ∧
        covering g b n = t ∧ shareOf g (maskAt (some ξ) ((minds L).meanings h)) b n ρ = shareOf g (maskAt (some ξ) ((minds L).meanings h')) b n ρ := by
      by_cases used : usedBy g ss k (g.rounds + 2) (k + t); swap
      · rw [mask t lt, mask t lt, longMask, Hid.long, Hid.wide, funext fun l : List ℕ => (em _).elim (fun u => calm.late _ ((talk.1.lates _ u).resolve_right
          fun ⟨_, _, c, d, _⟩ => used ((Ledger.long_inj d).1 ▸ c)) h h' e₀) (e.idle (k + t) (l.headD 0) (.inr (by simpa using lt)))]
        exact .inl rfl
      obtain ⟨b, -, i, y, c⟩ := used; obtain rfl := Nat.add_left_cancel c
      obtain ⟨a, u, c⟩ | ⟨a, c⟩ := y.cases; swap; · exact .inl (c ▸ pads _ a.2)
      rw [mask _ lt, mask _ lt]
      obtain ⟨rfl, rfl⟩ | a := a; · exact (a₁.2 h h' e.spend).imp_right fun z => ⟨_, _, 0, u, c.symm, z.2⟩
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero a.1.ne'
      refine ((a₃ b u.1 i a.2).2 h h' e.spend).imp_right fun z => ⟨_, _, upToRound b ρ, u, c.symm, ?_⟩
      simpa only [Mind.entry, if_pos (show i < g.at' b from a.2), covered.summed e₀ pads, add_right_inj] using z.2
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 m).1; have lt := Nat.lt_of_add_lt_add_left (mem_Ico.1 m).2
    rw [← mask t lt, ← mask t lt]
    exact (rest t lt).elim id fun ⟨_, _, _, u, c, _⟩ => c ▸ masks_follow ok (fun t lt => rest t (by omega)) u
  replace a₁ := a₁.1 h p; replace a₂ u lt := (a₂ u lt).1 h p; replace a₃ a m i l := (a₃ a m i l).1 h p; dsimp only at a₁ a₂ a₃
  have σ : maskAt (some ξ) μ = maskAt (some ξ) ((minds L).meanings h) := by
    funext t; simp only [maskAt, Option.elim, SecretV.at, same]; rfl
  rw [gains.worth, State.worth_scale, σ, gained, ← a₁, sub_self, claimed_eq, upTo_honest (eps := eps) low pos (fun a m i l => by
    rw [a₃ a m i (by omega), Mind.entry, if_pos l, shareOf, shareOf, shareF_congr g (ρ := upToRound a ρ) (ρ' := ρ) fun b x => if_pos (by omega), add_sub_cancel_right]) _ le_rfl,
    part_last ended.zero, sum_congr rfl (g := fun n => eps * ss[n]!.product ρ g.rounds (fun i => (minds L).factors n i h ρ +
      (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * maskAt (some ξ) ((minds L).meanings h) (g.masks + (padsOf.V (ss.take n) + i))) -
      ∑ i ∈ range ss[n]!.unknown.length, out.left[n]!.coefs[i]! * (minds L).factors n i h ρ) fun n m => ?_, sum_sub_distrib, ← mul_sum]
  · rw [show (minds L).summed g ss (some ξ) h ρ = _ + _ from rfl, paddedAt]; simp only [ρ, gain]
    generalize (∑ n ∈ range ss.length with Summand.masked.V (ss[n]!), ss[n]!.product _ _ _) = Z
    ring
  have lt := mem_range.1 (mem_filter.1 m).1; have yes := (mem_filter.1 m).2; have le := pads_le lt yes lt
  rw [List.take_length] at le
  have val i (l : i ∈ range _) := (a₂ _ (by have := mem_range.1 l; omega)).trans (padded_at (g := g) (ξ := ξ) (minds L) h ρ lt yes (mem_range.1 l))
  rw [sub_eq_add_neg _ (Finset.sum ..), ← sum_neg_distrib]
  exact congrArg₂ (· + ·) (congrArg (fun x => _ * (_ * x)) (prod_congr rfl fun i l => congrArg (· ^ _) (val i l))) (sum_congr rfl fun i l => by rw [val i l]; ring)
/-- **Products of arrays**, from the registers of operands, behind the hint products. -/
theorem hp_sumcheck_dense (fits : ∀ x ∈ ss, Summand.fits.V x g true) (pool : ∀ t < g.masks + padsOf.V ss,
      (∀ h, maskAt (some ξ) ((minds L).meanings h) t = longMask (k + t) h) ∧ ¬L.own.spent (k + t) ∧ k + t < 2 ^ 42)
    (settled : ∀ n < ss.length, ∀ i < ss[n]!.unknown.length, ∀ l, InBox l (ss[n]!.sizes ss[n]!.unknown[i]!.1) → L.Plainly ((minds L).operand n i · l)) :
    hp A (sumcheck.V g ss (some ξ) bits 0 risk) s (thought L (Mind.products g ss)) fun out s' L' => ∃ eps,
      Ended g ss 0 eps out ∧ (∃ δ, Gains (s.scale (gain g eps out)) s' δ) ∧ Talked (thought L (Mind.products g ss)) L' k (g.masks + padsOf.V ss) ∧
      ∀ h, L'.good h → ∀ μ : Meanings, μ ξ.key = (minds L).secret ξ.key h → s'.worth μ + ∑ n ∈ range ss.length, out.left[n]!.owed ss[n]! ((minds L).operand n · h) =
        gain g eps out * (s.worth μ + ∑ n ∈ range ss.length, ss[n]!.value ((minds L).operand n · h)) := by
  let _ := A.judge
  have fit n (h : n ∈ range ss.length) := fits ss[n]! (by simp [mem_range.1 h])
  refine hp_mono (hp_sumcheck fine linearM (calm.think _) (fun x m => fits_within (fits x m)) ⟨by rw [minds_thought]; exact pool, fun h h' e => ?_⟩) ?_
  · have same (n : ℕ) (lt : n < ss.length) i (l : i < ss[n]!.unknown.length) ρ : ss[n]!.operand ρ ((minds L).operand n · h) i = ss[n]!.operand ρ ((minds L).operand n · h') i := overAll_congr fun is m => by
      simp only [show _ = _ from settled n lt i l is m h h' { e with }]
    rw [minds_thought]
    exact ⟨funext fun ρ => sum_congr rfl fun n m => congrArg (_ * ·) (prod_congr rfl fun i l => congrArg (· ^ _) (same n (mem_range.1 (mem_filter.1 m).1) i (mem_range.1 l) ρ)),
      fun n lt _ i l => funext (same n lt i l)⟩
  rintro out s' (L' : Ledger) ⟨eps, ended, gains, talked, said⟩
  rw [minds_thought] at said
  refine ⟨eps, ended, gains, talked, fun h p μ same => ?_⟩
  let Y n i := (minds L).operand n i h
  let pad n i := if Summand.masked.V ss[n]! then maskAt (some ξ) ((minds L).meanings h) (g.masks + (padsOf.V (ss.take n) + i)) else 0
  have all : (Mind.products g ss (minds L)).summed g ss (some ξ) h = fun ρ => ∑ n ∈ range ss.length,
      ss[n]!.product ρ g.rounds fun i => ss[n]!.operand ρ (Y n) i + (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * pad n i := funext fun ρ => by
    simp only [Mind.summed, Mind.products, paddedAt, sum_filter, ← sum_add_distrib, pad]
    exact sum_congr rfl fun n _ => by by_cases h : Summand.masked.V ss[n]! <;> simp only [h] <;> simp <;> rfl
  have := said h p (by
    rw [all]; refine fun a m ρ => shallow_sum _ fun n k => low_product (fit n k) _ _ (fun h => funext fun i => ?_) a m ρ
    exact if_neg fun m => h ⟨rfl, m⟩) μ same
  rw [all, cubeOf, sum_comm] at this
  rw [← sum_congr rfl fun n k => cube_product (fit n k) (Y n) (pad n) (g.rounds - 1)]
  refine Eq.trans (Eq.symm ?_) this
  simp only [Mind.products]
  rw [add_assoc, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun n k => ?_)
  have left := ended.at (mem_range.1 k)
  obtain ⟨kept, some, -, -, axes, -⟩ := of_decide_eq_true (fit n k)
  have mem i (h : i < ss[n]!.unknown.length) := axes ss[n]!.unknown[i]! (List.mem_append_right _ (by rw [getElem!_pos _ i h]; exact List.getElem_mem _))
  refine Eq.trans ?_ (sum_congr rfl (g := fun i => out.left[n]!.coefs[i]! * ss[n]!.operand (pointOf out.point) (Y n) i) fun i m =>
    congrArg _ (under_congr _ fun a h j lt => (left.weights a ((mem i (mem_range.1 m)).2.2 a h)).2 j lt)).symm
  by_cases h : Summand.masked.V ss[n]!
  · simp only [h]; simp [Y]
  have pos q (m : q ∈ ss[n]!.unknown) := (axes q (List.mem_append_right _ m)).1
  rw [if_pos h, if_neg h, left.plain h, ended.point.1, Summand.V.product]
  simp only [Summand.masked.V, kept, Bool.true_and, decide_eq_true_eq] at h
  generalize ss[n]!.unknown = u at *
  obtain _ | ⟨q, _ | ⟨q', u⟩⟩ := u
  · exact absurd rfl some
  · have := pos q (by simp); simp at h; simp [show q.2 = 1 by omega, mul_assoc, Y]
  · have := pos q (by simp); have := pos q' (by simp); simp at h; omega
end Readable.Direct.Mod.Sumcheck
