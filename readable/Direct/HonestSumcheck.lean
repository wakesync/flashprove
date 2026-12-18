-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest sum-check. -/
import Direct.HonestSumcheckTrace
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Sumcheck
open KL Finset Function
attribute [local irreducible] prime
variable [Setting] {A : Aim} {g : Degrees} {ss : List Summand.V} {masks : Option SecretV} {bits further : ℕ} {risk : ℚ≥0} {s : State} {L : Ledger}
  {cells : List ℕ → Cell} {more : ℕ → ℕ → Cell}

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
    m.padded g ss masks h ρ (padsOf.V (ss.take n) + i) = m.factors n i h ρ +
      (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * maskAt masks (m.meanings h) (g.masks + (padsOf.V (ss.take n) + i)) := by
  rw [Mind.padded, sum_eq_single_of_mem n (mem_filter.2 ⟨mem_range.2 lt, yes⟩) fun k a ne => sum_eq_zero fun j b => if_neg fun e => ?_]
  · simp only [add_right_inj, sum_ite_eq, mem_range, l, if_true]
  have := mem_range.1 b
  rcases lt_or_gt_of_ne ne with o | o
  · have := pads_le (mem_range.1 (mem_filter.1 a).1) (mem_filter.1 a).2 o; omega
  · have := pads_le lt yes o; omega
variable (g masks further cells more) in
/-- The cells that a sum-check uses up. -/
def spentBy (c : Cell) : Prop := (∃ m ∈ masks, ∃ l, In l (tops m.shape) ∧ cells l = c) ∨ ∃ a < g.rounds, ∃ j < further, more a j = c

variable (fine : s.Fine) (linear : ∀ m ∈ masks, IsLinearMap F m.entry) (calm : L.Calm)
include fine linear calm
/-- **Any polynomial**: the claim loses the sum over the cube, but for the value at the point. -/
theorem hp_sumcheck' (within : ∀ x ∈ ss, x.Within g.rounds) (covered : Covered g ss masks further L cells more) :
    hp A (sumcheck.V g ss masks bits further risk) s L fun out s' L' => let ρ := pointOf out.point
      (Ended g ss further out ∧ (∀ m ∈ masks, s'.Fixed m.key) ∧ (∃ δ, Gains s s' δ) ∧ L.Talked L' (spentBy g masks further cells more) ∧ ∀ h, L'.path h →
        (∀ a < g.rounds, ∀ j < further, out.messages[a]! [g.at' a + j] = L.mind.further a j h (upToRound a ρ)) ∧
        (Low g.rounds g.at' (L.mind.summed g ss masks h) → ∀ μ : Meanings, (∀ m ∈ masks, μ m.key = L.mind.secret m.key h) →
          s'.worth μ + (∏ a ∈ range g.rounds, ρ a)⁻¹ * L.mind.summand h ρ + ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!),
            ∑ i ∈ range ss[n]!.unknown.length, out.left[n]!.coefs[i]! * L.mind.factors n i h ρ =
          s.worth μ + cubeOf g.rounds (L.mind.summed g ss masks h))) ∧
      (masks = none → out.values.shape[0]! = padsOf.V ss ∧ ∀ h, L'.path h → (∀ u < padsOf.V ss, out.values [u] = L.mind.padded g ss masks h ρ u) ∧
        ∀ a < g.rounds, ∀ i < g.at' a, out.messages[a]! [i] = L.mind.entry g ss masks h 1 (upToRound a ρ) a i) := by
  let _ := A.judge
  refine hp_bar_last (hp_mono (hp_trace covered fine linear within calm.going) ?_)
  rintro out s' (L' : Ledger) ⟨ended, fixed, ⟨pos, some', ok⟩, talk, mu, eps, v, ⟨ne, one, hv, wide⟩, gains, said⟩
  set ρ := pointOf out.point
  refine ⟨spentBy g masks further cells more, ⟨ended, fixed, ⟨_, gains⟩, ?_, fun h p => ⟨fun a m j l => ?_, fun low μ same => ?_⟩⟩,
    fun e => ⟨wide, fun h p => ⟨fun u l => (congrFun hv u).symm.trans ((said h p).2.1 u l), fun a m i l => one e ▸ (said h p).2.2 a m i (by omega)⟩⟩⟩
  · have pool (yes : masks.isSome) t (lt : t < g.masks + padsOf.V ss) : spentBy g masks further cells more (cells [t]) :=
      let ⟨m, e⟩ := Option.isSome_iff_exists.1 yes; .inl ⟨m, e, _, covered.inside e lt, rfl⟩
    refine talk.talked calm ?_ ?_ <;> rintro _ ⟨b, -, l, x, rfl⟩ <;> have ok := ok x.1
    · obtain ⟨i, rfl, ⟨a, u, c⟩ | ⟨a, c⟩ | ⟨a, c⟩⟩ := x.cases (cells := cells) (more := more) <;> rw [c]
      exacts [pool x.1 _ (by have := u.lt ok; omega), .inr ⟨_, by omega, _, by omega, rfl⟩, pool x.1 _ (by omega)]
    intro h h' e
    have e₀ := (talk.le.trans (Ledger.le_bar _)).same h h' e
    have e₁ : if masks.isSome then L.Same h h' else L.path h ∧ L.path h' := (if_pos x.1).mpr e₀
    obtain ⟨a₁, a₂, a₃⟩ := said h e.left; obtain ⟨b₁, b₂, b₃⟩ := said h' e.right
    have pads u (lt : u < padsOf.V ss) : maskAt masks (L.mind.meanings h) (g.masks + u) = maskAt masks (L.mind.meanings h') (g.masks + u) := by
      have := covered.padded e₁ ρ u
      rw [← a₂ u lt, ← b₂ u lt, sub_self, sq, ← mul_sub_one, zero_eq_mul, mul_eq_zero, sub_eq_zero, sub_eq_zero] at this
      exact this.resolve_left (·.elim (prod_ne_zero_iff.1 ended.ne _ (mem_range.2 (by omega))) (pos _ (by omega)).2)
    have rest {b l} (y : isEntry g ss masks further b l) : h.tape (cellOf g cells more b l) = h'.tape (cellOf g cells more b l) ∨ ∃ n ρ, Entry g b n ∧
        cellOf g cells more b l = cells [covering g b n] ∧ shareOf g (maskAt masks (L.mind.meanings h)) b n ρ = shareOf g (maskAt masks (L.mind.meanings h')) b n ρ := by
      obtain ⟨i, rfl, ⟨a, u, c⟩ | ⟨a, c⟩ | ⟨a, c⟩⟩ := y.cases (cells := cells) (more := more) <;> rw [c]
      · obtain ⟨rfl, rfl⟩ | a := a; · exact .inr ⟨_, 0, u, rfl, a₁.symm.trans b₁⟩
        have := u.1; have := (a₃ (b - 1) (by omega) i (by omega)).symm.trans (b₃ _ (by omega) i (by omega))
        rw [Mind.entry, Mind.entry, if_pos a.2, if_pos a.2, covered.summed e₁ pads, add_right_inj, Nat.sub_add_cancel a.1] at this
        exact .inr ⟨_, _, u, rfl, this⟩
      · have := (a₃ (b - 1) (by omega) i (by omega)).symm.trans (b₃ _ (by omega) i (by omega))
        rw [Mind.entry, Mind.entry, if_neg (by omega), if_neg (by omega)] at this
        exact .inl (by simpa only [this, sub_right_inj] using (covered.more (b - 1) (by omega) (i - g.at' (b - 1)) (by omega)).2.2.2.2 (upToRound (b - 1) ρ) h h' e₀)
      · exact .inl (by rw [← covered.mask x.1 h (by omega), ← covered.mask x.1 h' (by omega), pads _ a.2])
    refine (rest x).elim id fun ⟨n, _, u, c, _⟩ => ?_
    have := u.lt ok
    beta_reduce; rw [c, ← covered.mask x.1 h (by omega), ← covered.mask x.1 h' (by omega)]
    refine masks_follow ok (fun t lt => ?_) u
    rw [covered.mask x.1 h (by omega), covered.mask x.1 h' (by omega)]
    by_cases used : L'.masks (cells [t])
    · obtain old | ⟨b, -, l, y, c⟩ := talk.masks _ used; · exact .inl (calm.masks _ old h h' e₀)
      exact (rest y).imp (c ▸ ·) fun ⟨n, ρ, u, c', z⟩ => ⟨b, n, ρ, u, covered.inj x.1 (by have := u.lt ok; omega) (by omega) (c'.symm.trans c), z⟩
    · obtain ⟨m, yes⟩ := Option.isSome_iff_exists.1 x.1
      obtain ⟨-, -, key, i, c⟩ := (covered.pool m yes).1.1.2 [t] (covered.inside yes (by omega))
      exact .inl (c ▸ e.barred _ key i (.inr (c ▸ pool x.1 t (by omega))) (c ▸ used))
  · rw [(said h p).2.2 a m _ (by omega), Mind.entry, if_neg (by omega), Nat.add_sub_cancel_left]
  obtain ⟨a₁, a₂, a₃⟩ := said h p
  have σ : maskAt masks μ = maskAt masks (L.mind.meanings h) := by
    cases masks with | none => rfl | some m => funext t; simp only [maskAt, Option.elim, SecretV.at, same m rfl]; rfl
  have nz := ended.ne
  rw [gains.worth, σ, gained, ← a₁, sub_self, claimed_eq, upTo_honest (eps := eps) low (fun a m => (pos a m).1) (fun a m i l => by
    rw [a₃ a m i (by omega), Mind.entry, if_pos l, shareOf, shareOf, shareF_congr g (ρ := upToRound a ρ) (ρ' := ρ) fun b x => if_pos (by omega), add_sub_cancel_right]) _ le_rfl,
    part_last ended.zero, sum_congr rfl (g := fun n => (∏ a ∈ range g.rounds, ρ a)⁻¹ * ss[n]!.product ρ g.rounds (fun i => L.mind.factors n i h ρ +
      (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * maskAt masks (L.mind.meanings h) (g.masks + (padsOf.V (ss.take n) + i))) -
      ∑ i ∈ range ss[n]!.unknown.length, out.left[n]!.coefs[i]! * L.mind.factors n i h ρ) fun n m => ?_, sum_sub_distrib, ← mul_sum]
  · rw [show L.mind.summed g ss masks h ρ = _ + _ from rfl, paddedAt]; simp only [ρ]
    generalize (∑ n ∈ range ss.length with Summand.masked.V (ss[n]!), ss[n]!.product _ _ _) = Z
    field_simp; ring
  have lt := mem_range.1 (mem_filter.1 m).1; have yes := (mem_filter.1 m).2; have le := pads_le lt yes lt
  rw [List.take_length] at le
  have val i (l : i ∈ range _) := (a₂ _ (by have := mem_range.1 l; omega)).trans (padded_at (g := g) (masks := masks) L.mind h ρ lt yes (mem_range.1 l))
  rw [sub_eq_add_neg _ (Finset.sum ..), ← sum_neg_distrib]
  exact congrArg₂ (· + ·) (congrArg (fun x => _ * (_ * x)) (prod_congr rfl fun i l => congrArg (· ^ _) (val i l))) (sum_congr rfl fun i l => by rw [val i l]; ring)
theorem hp_sumcheck (within : ∀ x ∈ ss, x.Within g.rounds) (covered : Covered g ss masks further L cells more) :
    hp A (sumcheck.V g ss masks bits further risk) s L fun out s' L' => let ρ := pointOf out.point
      Ended g ss further out ∧ (∀ m ∈ masks, s'.Fixed m.key) ∧ (∃ δ, Gains s s' δ) ∧ L.Talked L' (spentBy g masks further cells more) ∧ ∀ h, L'.path h →
        (∀ a < g.rounds, ∀ j < further, out.messages[a]! [g.at' a + j] = L.mind.further a j h (upToRound a ρ)) ∧
        (Low g.rounds g.at' (L.mind.summed g ss masks h) → ∀ μ : Meanings, (∀ m ∈ masks, μ m.key = L.mind.secret m.key h) →
          s'.worth μ + (∏ a ∈ range g.rounds, ρ a)⁻¹ * L.mind.summand h ρ + ∑ n ∈ range ss.length with Summand.masked.V (ss[n]!),
            ∑ i ∈ range ss[n]!.unknown.length, out.left[n]!.coefs[i]! * L.mind.factors n i h ρ =
          s.worth μ + cubeOf g.rounds (L.mind.summed g ss masks h)) :=
  letI := A.judge; hp_mono (hp_sumcheck' fine linear calm within covered) fun _ _ _ => And.left
def _root_.Readable.Outcome.V.Says (out : Outcome.V) (f : ℕ → ℕ → F) : Prop := let l := out.messages ++ [out.values]
  ∀ a < l.length, ∀ i < l[a]!.shape[0]!, l[a]! [i] = f a i
/-- **Products of arrays**, from the registers of operands, behind the hint products. -/
theorem hp_sumcheck_dense {f} (fits : ∀ x ∈ ss, Summand.fits.V x g masks.isSome)
    (pool : ∀ m ∈ masks, L.Masks m cells ∧ ∃ n, m.shape = [n] ∧ g.masks + padsOf.V ss ≤ n)
    (settled : ∀ h h', (if masks.isSome then L.Same h h' else L.path h ∧ L.path h') → ∀ n < ss.length, ∀ i < ss[n]!.unknown.length,
      ∀ l, List.Forall₂ (· < ·) l (ss[n]!.sizes ss[n]!.unknown[i]!.1) → f n (L.mind.operand n · h) i l = f n (L.mind.operand n · h') i l) :
    hp A (sumcheck.V g ss masks bits 0 risk) s (L.think (Mind.products g ss f)) fun out s' L' =>
      (Ended g ss 0 out ∧ (∀ m ∈ masks, s'.Fixed m.key) ∧ (∃ δ, Gains s s' δ) ∧ (L.think (Mind.products g ss f)).Talked L' (spentBy g masks 0 cells 0) ∧
      ∀ h, L'.path h → ∀ μ : Meanings, (∀ m ∈ masks, μ m.key = L.mind.secret m.key h) →
        s'.worth μ + ∑ n ∈ range ss.length, out.left[n]!.owed ss[n]! (f n (L.mind.operand n · h)) = s.worth μ + ∑ n ∈ range ss.length, ss[n]!.value (f n (L.mind.operand n · h))) ∧
      (masks = none → out.values.shape[0]! = padsOf.V ss ∧ ∀ h, L'.path h → out.Says (bareEntry g ss (fun n => f n (L.mind.operand n · h)) (pointOf out.point))) := by
  let _ := A.judge
  have fit n (h : n ∈ range ss.length) := fits ss[n]! (by simp [mem_range.1 h])
  refine hp_mono (hp_sumcheck' (more := 0) fine linear (calm.think _) (fun x m => fits_within (fits x m)) ⟨pool, fun h h' e => ?_, nofun⟩) ?_
  · have same (n : ℕ) (lt : n < ss.length) i (l : i < ss[n]!.unknown.length) ρ : ss[n]!.operand ρ (f n (L.mind.operand n · h)) i = ss[n]!.operand ρ (f n (L.mind.operand n · h')) i := overAll_congr fun is m => by
      simp only [settled h h' (by split at e <;> rename_i c; exacts [(if_pos c).mpr { e with }, (if_neg c).mpr e]) n lt i l is m]
    exact ⟨funext fun ρ => sum_congr rfl fun n m => congrArg (_ * ·) (prod_congr rfl fun i l => congrArg (· ^ _) (same n (mem_range.1 (mem_filter.1 m).1) i (mem_range.1 l) ρ)),
      fun n lt _ i l => funext (same n lt i l)⟩
  rintro out s' (L' : Ledger) ⟨⟨ended, fixed, gains, talked, said⟩, bare⟩
  refine ⟨⟨ended, fixed, gains, talked, fun h p μ same => ?_⟩, ?_⟩; swap
  · rintro rfl; obtain ⟨wide, bare⟩ := bare rfl
    refine ⟨wide, fun h p a m i l => ?_⟩
    have len : out.messages.length = g.rounds := by simpa using congrArg List.length ended.messages
    unfold bareEntry; split
    · rw [snoc_old (by omega)] at l ⊢
      have := List.getElem_of_eq ended.messages (i := a) (by simpa [len])
      rw [List.getElem_map, ← getElem!_pos] at this
      replace l : i < g.at' a := by simpa [this, -List.getElem!_eq_getElem?_getD] using l
      rw [(bare h p).2 a ‹_› i l, Mind.entry, if_pos l, show Mind.summed _ _ _ _ _ = fun ρ => ∑ n ∈ range ss.length, ss[n]!.product ρ g.rounds (ss[n]!.operand ρ (f n (L.mind.operand n · h))) from funext fun ρ => ?_]
      · simp [shareOf, maskAt]
      simp only [Mind.summed, Ledger.think, Mind.products, paddedAt, sum_filter, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => by by_cases h : Summand.masked.V ss[n]! <;> simp only [h] <;> simp [maskAt]
    · obtain rfl : a = out.messages.length := by simp at m; omega
      rw [snoc_new] at l ⊢; rw [(bare h p).1 i (wide ▸ l)]; simp [Mind.padded, maskAt, Ledger.think, Mind.products]
  let Y n i := f n (L.mind.operand n · h) i
  let pad n i := if Summand.masked.V ss[n]! then maskAt masks (L.mind.meanings h) (g.masks + (padsOf.V (ss.take n) + i)) else 0
  have all : (L.think (Mind.products g ss f)).mind.summed g ss masks h = fun ρ => ∑ n ∈ range ss.length,
      ss[n]!.product ρ g.rounds fun i => ss[n]!.operand ρ (Y n) i + (ρ (g.rounds - 1) ^ 2 - ρ (g.rounds - 1)) * pad n i := funext fun ρ => by
    simp only [Mind.summed, Ledger.think, Mind.products, paddedAt, sum_filter, ← sum_add_distrib, pad]
    exact sum_congr rfl fun n _ => by by_cases h : Summand.masked.V ss[n]! <;> simp only [h] <;> simp <;> rfl
  have := (said h p).2 (by
    rw [all]; refine fun a m ρ => shallow_sum _ fun n k => low_product (fit n k) _ _ (fun h => funext fun i => ?_) a m ρ
    clear all said; cases masks <;> simp_all [pad, maskAt]) μ same
  rw [all, cubeOf, sum_comm] at this
  rw [← sum_congr rfl fun n k => cube_product (fit n k) (Y n) (pad n) (g.rounds - 1)]
  refine Eq.trans (Eq.symm ?_) this
  simp only [Ledger.think, Mind.products]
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
end Readable.Direct.Sumcheck
