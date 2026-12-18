-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover tells a tensor, and the masks hide it. -/
import Direct.Tell
import Direct.HonestLogic
noncomputable section
namespace Readable.Direct
open List KL
variable [Setting] {a : Tensor.V} {v : Axis} {A : Axes} {x : SecretV} {s : State} {L : Ledger} {aim : Aim} {η : Place}
theorem spelled_two {f} (p : Proper (v :: A)) (h : ReadsOnly f (· ∈ v :: A)) (r : InRange η) : spelled f [[v], A] [η v, index A η] = f η := by
  have q : Proper A := p.of_sub (nodup_cons.1 p.1).2 (subset_cons_self ..)
  rw [spelled, show flatten [[v], A] = v :: A by simp, sumOn_congr (g := fun ξ => if ∀ w ∈ v :: A, ξ w = η w then f ξ else 0) .zero fun ξ i _ => ?_,
    sumOn_single p.1 η fun w m => r w (p.2.2 w m)]
  · exact h _ _ fun _ m => if_pos m
  · refine if_congr ?_ rfl rfl
    simp only [flat_map']; simp only [map_cons, map_nil, index_one, forall_mem_cons, cons.injEq, and_true]
    exact and_congr_right fun _ => ⟨index_inj i r q.volume_pos, index_congr⟩
/-- **Honest.** For meanings that have the prover's masks, the claim gains minus the tensor's term. -/
theorem hp_tellUnder {cells} (fine : s.Fine) (linear : IsLinearMap F x.entry) (p : Proper (v :: A)) (c : v.size = Setting.parameters.cards)
    (calm : L.Calm) (masks : L.Masks x cells)
    (shape : x.shape = sizes (v :: A)) (settled : L.Settled fun h => a.val (L.mind.get "table" · h)) :
    hp aim (tellUnder.V a (v :: A) x) s L fun q s' L' => q.1.shape = [v.size, Readable.volume A] ∧ CoinsOn a (v :: A) q.2 ∧
      L.Spent L' (fun z => ∃ l, In l (tops x.shape) ∧ cells l = z) ∧ (∃ h, L'.path h) ∧ L.mind.Keeps L'.mind ∧ L'.words = L.words ∧ L'.own = L.own ∧
      ∃ δ, Gains s s' δ ∧ ∀ h, L'.path h → SentAs a v A q.1 (L.mind.get "table" · h) (L.mind.of x h) ∧ ∀ μ, x.at μ = L.mind.of x h →
        δ μ + weighedBy q.2 (v :: A) (a.onAxes (v :: A) (L.mind.get "table" · h)) = 0 := by
  letI := aim.judge; unfold tellUnder.V V.telling
  refine hp_bind (hp_wp (wp_require fun fit => ?_)); refine hp_bind (hp_ghost (hp_bind (hp_pure (hp_bind ?_))))
  have sub := sub_of_within fit
  have q : Proper A := p.of_sub (nodup_cons.1 p.1).2 (subset_cons_self ..)
  have pos := p.2.2 v (by simp); have pos' := q.volume_pos
  have : ∀ l, ∃ η, InRange η ∧ (In l (tops [v.size, Readable.volume A]) → l = [η v, index A η]) := fun l => by
    by_cases m : In l (tops [v.size, Readable.volume A]); swap; · exact ⟨0, .zero, (m ·|>.elim)⟩
    obtain ⟨i, hi, j, hj, rfl⟩ := m.two; beta_reduce at hi hj
    obtain ⟨η, r, e, rfl⟩ := exists_index q.1 (InRange.zero.update (v := v) (i := i) (by omega)) (i := j) (by omega)
    exact ⟨η, r, fun _ => by rw [e v (nodup_cons.1 p.1).1, Function.update_self]⟩
  choose place within' at' using this
  have box {η} (r : InRange η) : In ((v :: A).map η) (tops x.shape) := shape ▸ (inBox_map p r).in
  generalize hf : (fun m : Mind => m.say _) = f
  have next h η (r : InRange η) : clip (tops [v.size, Readable.volume A]) ((L.think f).mind.next h) [η v, index A η] =
      a.val (L.mind.get "table" · h) η + L.mind.of x h ((v :: A).map η) := by
    rw [clip_inside (.cons (r v pos) (.cons (index_lt r pos') .nil)), ← hf]
    simp only [Ledger.think, Mind.say, Mind.set, Mind.next, Function.update_self]
    exact spelled_two p (fun _ _ e => congrArg₂ _ (val_congr fun u m => e u (sub m)) (congrArg _ (map_congr_left e))) r
  have free : (L.think f).Free false [v.size, Readable.volume A] fun l => cells ((v :: A).map (place l)) :=
    ⟨fun l m l' m' e => by
      have := map_inj_left.1 (masks.1.1 (box (within' l)) (box (within' l')) e)
      rw [at' l m, at' l' m', this v (by simp), index_congr fun u k => this u (by simp [k])], fun l _ => masks.1.2 _ (box (within' l))⟩
  rw [← c]
  refine hp_masked calm.going nofun (fun _ => nofun) free fun id y e => hp_some fun h₀ some => hp_bind (hp_of (wp_mapM
    (fun done ks s' => (∃ u o, s' = s.at u o) ∧ ks.length = done.length) ⟨⟨_, _, rfl⟩, rfl⟩ ?_) ?_)
  · rintro _ _ _ _ _ - ⟨⟨_, _, rfl⟩, len⟩; exact wp_coins_all fun _ _ _ _ _ => ⟨⟨_, _, rfl⟩, by simp [len]⟩
  rintro ks _ ⟨⟨_, _, rfl⟩, len⟩
  refine hp_of (wp_weighed fine linear) ?_
  rintro _ s' ⟨rfl, g⟩
  refine ⟨e, ⟨⟨p, sub⟩, len⟩, ⟨(L.le_think f).trans ((Ledger.le_mask free).trans (Ledger.le_said ..)), (calm.think f).mask free fun h h' same eq l m => ?_,
    fun _ => Or.imp_right fun ⟨l, _, u⟩ => ⟨_, box (within' l), u⟩⟩, ⟨_, some⟩, fun n ne _ => hf ▸ Function.update_of_ne ne .., rfl, rfl, _, g.at, fun h k => ?_⟩
  · have := congrFun eq l
    rw [at' l m, tail_cons, next h _ (within' l), next h' _ (within' l), masks.2 _ _ (box (within' l)), masks.2 _ _ (box (within' l)),
      show a.val _ = a.val _ from settled h h' ((L.le_think f).same _ _ same)] at this
    exact add_left_cancel this
  · have said : SentAs a v A y _ _ := fun η r => (congrFun k.2 _).symm.trans (next h η r)
    refine ⟨said, fun μ u => ?_⟩
    rw [add_comm, ← weighedBy_add, u]
    exact (overAll_congr fun l m => mul_eq_zero_of_right _ ((sentAs_iff p sub).1 said l m)).trans (overAll_zero _)
end Readable.Direct
