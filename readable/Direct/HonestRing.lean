-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the ring. -/
import Direct.StageRingAt
import Direct.HonestBits
import Direct.HonestCommit
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Direct.Ring
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {ys : List Readable.Whole}
local notation "c" => cardCount
theorem serves_addSums {sheet shape} {most : ℕ} (settled : L.Settled L.mind.next) (small : ∀ h, L.path h → ∀ l, InBox l (c :: shape) → Small most (L.mind.next h l)) :
    Serves A (Sheet.addSums.V sheet shape most) o s L 0 0 fun Z o' s' L' => s' = s ∧ L' = L.think (·.fill Z L.mind.next) ∧ Gentle o s L o' s' L' ∧
      o' = { o with sheets := o'.sheets, bounded := o'.bounded } ∧ Z.Picks ∧ Z.key = key o sheet ∧ Z.shape = c :: shape ∧ L'.Has Z L.mind.next :=
  serves_of fun h => hp_add_fill h (fun _ => rfl) (fun l _ => (settled.map (· l)).but) fun Z o' w g e picks even named key ⟨shape, _⟩ has => by
  let _ := A.judge
  refine hp_bind ((serves_bound picks.linear even named has (settled.mono w.after.le) fun h p l m => ?_).use w.sure ?_)
  · obtain ⟨n, a, b, d⟩ := small h p l (shape ▸ m)
    have : (most : ℤ) < 2 ^ most.size := by exact_mod_cast Nat.lt_size_self most
    exact ⟨n, by rw [Nat.add_sub_cancel]; omega, by rw [Nat.add_sub_cancel, pow_succ]; omega, d⟩
  · rintro _ o'' _ _ w' ⟨rfl, rfl, e'⟩
    exact hp_pure ⟨w.trans w', rfl, rfl, { g with light := by rw [e']; exact g.light }, by rw [e', e], picks, key, shape, has⟩
/-- Tensor i is operand i of summand 0. -/
def Mind.wholes (m : Mind) (h : Hid) (i card run row column : ℕ) : F := m.operand 0 i h [card, run, row, column]
theorem serves_ringUnder (top) (settled : ∀ i, L.Settled (L.mind.operand 0 i))
    (small : ∀ h, L.good h → Each ys (L.mind.wholes h) c fun i => Small (2 ^ ys[i]!.bits)) : Serves A (ringUnder.V top ys) o s L 0
    (fun b h _ => left ys (L.mind.wholes h) b) fun b o' s' L' => b.2.1.length = ys.length ∧ o.Light s L o' s' L' := serves_of fun sure => by
  let _ := A.judge
  have state {o : Oracles.V} {s L} (h : o.Sure s L) : s.Fine := let ⟨_, _, f⟩ := h.shape; f.state.1
  unfold ringUnder.V
  obtain ⟨nodup, all, R, e⟩ := reaches_ok (top := top) (ys := ys)
  rw [e] at nodup all; rw [show (top :: ys.map (·.reach)).eraseDups = _ from e]; clear e
  refine hp_bind (hp_lift (hp_pure (hp_bind (hp_wp (wp_ringSums fun _ => hp_bind (hp_lift (hp_wp (wp_require fun e => ?_))))))))
  replace e : parts ys top = 1 := of_decide_eq_true e
  simp only [(runs_eq all).1, runs_sum]; rw [(runs_eq all).2.1, (runs_eq all).2.2]
  refine hp_bind (hp_lift (hp_wp (wp_work fun u op => hp_bind (hp_wp (wp_pools_all fun raw => ?_)))))
  have w₀ := went_gains sure ((Gains.refl (state sure)).to_at u op)
  refine hp_bind (serves_newSheet.use w₀.sure ?_)
  rintro sheet o₁ s₁ L w₁ ⟨rfl, g₁, -⟩
  rw [sumsOf, ← List.map_prod_left_eq_zip, List.mapM_map]
  let said ρ (m : Mind) := (m.ringSums ys (pools (padded ys) raw) ρ).next
  refine hp_then (hp_mapM (fun l Zs p L' => Went o₁ s₁ L p.1 p.2 L' 0 0 ∧ Gentle o₁ s₁ L p.1 p.2 L' ∧
    List.Forall₂ (fun ρ Z => Z.Picks ∧ Z.shape = [c, 27 * parts ys ρ, 32] ∧ L'.Has Z (said ρ L.mind)) l Zs)
    ⟨.refl w₁.sure, .refl, .nil⟩ fun _ ρ _ _ ⟨o', s'⟩ L' _ ⟨w, g, old⟩ => ?_) ?_
  · obtain ⟨a, b, d, f⟩ := sure_keeps (f := Mind.ringSums ys (pools (padded ys) raw) ρ) w.sure fun _ n _ => Mind.get_set_ne n
    have same : said ρ L'.mind = said ρ L.mind := by simp only [said, Mind.ringSums, Mind.next_say, Mind.operand, g.operand]; congr!
    refine hp_bind (hp_lift (hp_ghost ((serves_addSums ?_ fun h _ l _ => ?_).use a ?_)))
    · intro h h' e; change said ρ _ h = said ρ _ h'
      rw [same]; simp only [said, Mind.ringSums, Mind.next_say, fun i => settled i h h' (w.after.le.same h h' (b.le.same h h' e))]
    · erw [Mind.next_say]; dsimp only; split; exacts [‹_›, ⟨0, by simp⟩]
    rintro Z o₂ _ _ w₂ ⟨rfl, -, g₂, -, picks, -, shape, has⟩
    exact ⟨(w.trans (went_ledger ⟨a, b, d⟩)).trans w₂, (g.trans ⟨f, fun _ => id, Mind.get_set_ne (by decide)⟩).trans g₂,
      List.rel_append (old.imp fun _ _ q => ⟨q.1, q.2.1, (q.2.2.after b).after w₂.after⟩) (.cons ⟨picks, shape, same ▸ has⟩ .nil)⟩
  rintro Zs ⟨o₂, s₂⟩ L₂ ⟨w₂, g₂, each⟩
  refine hp_bind (serves_commit.use w₂.sure fun _ o₃ s₃ L₃ w₃ k₃ => ?_)
  hp_step; refine hp_wp (wp_coins_all fun _ _ _ _ _ => ?_)
  hp_step; refine hp_wp (wp_coins_all fun k _ _ _ _ => ?_)
  refine hp_bind (hp_of (wp_mapM_each (fun p => ∃ u v, p = (o₃, s₃.at u v)) (fun q w => w.shape = [q.1]) ⟨_, _, rfl⟩ ?_) ?_)
  · rintro _ - _ ⟨_, _, rfl⟩; exact wp_lift (wp_bind (wp_coins_all fun _ _ _ _ _ => wp_pure ⟨rfl, _, _, rfl⟩))
  rintro ws _ ⟨on, _, _, rfl⟩
  have at' n (lt : n < (top :: R).length) := (List.forall₂_iff_get.1 each).2 n lt (each.length_eq ▸ lt)
  hp_sure wp_ringAt nodup all (.cons (e ▸ rfl : one.shape = _) (List.forall₂_map_left_iff.1 on)) ((state w₃.sure).at _ _) each.length_eq.symm
    (fun Z m => let ⟨n, lt, e⟩ := List.getElem_of_mem m; e ▸ (at' n (each.length_eq ▸ lt)).1.linear) _ k raw
  rintro _ s₄ ⟨u, v, w, δ, rfl, g, e⟩
  have w₄ := went_gains w₃.sure g.at
  have W := ((w₀.trans w₁).trans w₂).trans w₃
  refine hp_pure ⟨W.trans { w₄ with holds h D μ p valid r x := ?_ }, by simp [starts, padded_length],
    light_trans g₁.light (light_trans g₂.light (light_trans k₃.light (sure_gains w₃.sure g.at).2.2.2))⟩
  refine (holds_gains (w₃.sure.fine _ _ _ p).1 g.at).2 ?_
  rw [add_assoc, add_comm _ (δ μ)]; erw [e μ]
  refine (congrArg (o₃.Holds μ s₃ <| r + ·) (sum_eq_zero fun n lt => sum_eq_zero fun q hq => mul_eq_zero_of_right _ (sum_eq_zero fun card hc =>
    mul_eq_zero_of_right _ (sum_eq_zero fun t ht => mul_eq_zero_of_right _ ?_)))).mpr x
  rw [mem_range] at lt hq hc ht
  obtain ⟨-, shape, has⟩ := at' n lt
  rw [getElem!_pos _ n lt] at hq ⊢; simp only [List.get_eq_getElem] at shape has
  rw [gap, getElem!_pos Zs n (each.length_eq ▸ lt), has.after w₃.after h D μ p _ (shape ▸ .cons hc (.cons (by omega) (.cons (by omega) .nil)))]
  simp only [said, Mind.ringSums, Mind.next_say, List.getElem!_cons_zero, List.getElem!_cons_succ, two_digits (show t / 32 < 27 by omega), Nat.div_add_mod]
  exact sub_eq_zero.2 (if_pos (honest_small (pool_bit 0 _ _) (pool_bit 0 _ _) (pool_bit 0 _ _) (small h (W.after.le.good h ⟨p.path, valid⟩)) hc _ _ t)).symm
theorem serves_ringTest (settled : ∀ i, L.Settled (L.mind.operand 0 i))
    (small : ∀ h, L.good h → Each ys (L.mind.wholes h) c fun i => Small (2 ^ ys[i]!.bits)) : Serves A (ringTest.V ys) o s L 0
    (fun b h _ => left ys (L.mind.wholes h) b) fun b o' s' L' => b.2.1.length = ys.length ∧ o.Light s L o' s' L' := by
  simpa only [left_lowered, show (lowered _ ys).length = ys.length from List.length_map _] using! serves_ringUnder (ys := lowered _ ys) _ settled
    fun h g => each_lowered.2 fun i hi => lowered_at hi ▸ small h g i hi
end Readable.Direct
