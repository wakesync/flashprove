-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rounds, for the honest prover. -/
import Chain.Play
import Chain.FoldedHonest
import Direct.HonestStackReduce
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Chain
open KL hiding State Hid Mind
open Finset Direct Sumcheck
variable [M : Far]
theorem Pairs.rounds_honest {P : Pairs} {T L β} (all : ∀ c ∈ T.cells, ∀ r < rounds, P.Listed T r c) :
    ∀ n ≤ rounds, P.states T L 0 β = P.states T L n β + ∑ r ∈ range n, L.adds r (P.table T L r β)
  | 0, _ => by simp
  | n + 1, le => by rw [rounds_honest all n (by omega), round_honest le fun c m => all c m n le, sum_range_succ]; ring
theorem entry_eq (e) : 64 * (M.cards * (placeOfEntry e / 64) + cardOfEntry e) + placeOfEntry e % 64 = e := by
  rw [placeOfEntry, cardOfEntry, show (64 * _ + e % 64) / 64 = e / 64 / M.cards by omega, Nat.div_add_mod]; omega
variable [Setting] [Unclassed] {A : Aim} {x : Start.V} {o : Oracles.V} {s : State} {L : Ledger}
theorem hp_playRounds (sure : o.Sure s L) (leafy : L.Leafy (pairsIn x.regions <| L.tables ·)) : hp A (playRounds.V x) s L fun y s' L' =>
    Went o s L o s' L' 0 0 ∧ ∃ f ys drawn, Played x y f ys drawn ∧ ∀ r < rounds, L'.KnowsTree (f (r % pushes)) (ys r) fun h card j =>
      (pairsIn x.regions (L.tables h)).table x.tiling y.1.logs r x.beta (64 * (M.cards * (j / 64) + card) + j % 64) := by
  let _ := A.judge
  refine hp_bind (hp_wp (wp_require fun tab => hp_bind (hp_wp (gives_trees.wp ?_)))); rintro _ ⟨f, ys, empty, rfl⟩
  refine hp_then (hp_foldlM (fun l y s' L' => Went o s L o s' L' 0 0 ∧ y.2.size = l.length ∧ (∀ i < l.length, Words y.2[i]!.entry) ∧ ∃ ys,
    y.1 = (List.range pushes).map (shelf f ys l.length) ∧ ∀ r < l.length, Ledger.KnowsTree L' (f (r % pushes)) (ys r) fun h card j =>
      (pairsIn x.regions (L.tables h)).table x.tiling (x.logs y.2) r x.beta (64 * (M.cards * (j / 64) + card) + j % 64))
    ⟨.refl sure, rfl, nofun, ys, rfl, nofun⟩ ?_) ?_
  · rintro l r _ ⟨_, drawn⟩ s₁ (L₁ : Ledger) e ⟨went, size, words, ys, rfl, k⟩
    obtain ⟨lt, rfl⟩ : l.length < rounds ∧ l.length = r := by simpa [List.getElem?_eq_some_iff] using congrArg (·[l.length]?) e
    have i := Nat.mod_lt l.length pushes_le.1; have tables := went.after.registers "table" (by decide)
    unfold playRound.V; simp only [List.getElem?_map, List.getElem?_range i, Option.map, Option.elim, List.length_append, List.length_singleton]
    have one {v : Mind → _} := sure_keeps (f := fun m => m.operands (v m)) went.sure fun _ _ ne => Function.update_of_ne ne ..
    refine hp_bind (hp_ghost (hp_then (hp_commitTree one.1 { (empty _ i).1 with } fun h h' p q u => ?_) ?_))
    · simp only [Ledger.think, operand_eq, tables, Start.V.table]
      erw [show pairsIn _ _ = _ from leafy h h' (went.after.le.path p) (went.after.le.path q) u]; rfl
    rintro _ _ L₂ ⟨rfl, still, y, rfl, knows⟩
    have two := (went.trans (went_ledger ⟨one.1, one.2.1, one.2.2.1⟩)).trans (went_ledger ⟨still.1, still.2.1, still.2.2.1⟩)
    refine hp_bind (hp_wp (wp_work fun u v => hp_bind (hp_wp (wp_exponents ⊤ (fun _ => by simp [Pr_false]) fun t _ w _ _ => hp_pure
      ⟨two.trans (went_gains two.sure ((Gains.refl (fineP two.sure)).to_at ..)), by simp [size], words_push size words w, _, shelf_succ y, fun r m => ?_⟩))))
    have up := upto_push (x := x) size t
    simp only [Pairs.table_upto ⟨up.1, up.2.1, fun ρ a => up.2.2 ρ (a.trans_le (Nat.le_of_lt_succ m))⟩]
    obtain rfl | ne := eq_or_ne r l.length
    · rw [Function.update_self]; refine (congrArg _ (funext₃ fun _ _ _ => ?_)).mpr knows
      simp only [Ledger.think, operand_eq, tables, Start.V.table, pairOf, halves_val, show drawn.size = _ from size]
      refine Gf.ext_toNat ?_
      simp only [Gf.ofWords, Gf.toNat_ofNat, List.cons_append, List.nil_append, List.getElem!_cons_zero, List.getElem!_cons_succ]
      unfold Ledger.tables; generalize Pairs.table .. = z; have := z.toNat_lt; omega
    · rw [Function.update_of_ne ne]; exact (k r (by omega)).mono (one.2.1.le.trans still.2.1.le)
  rintro ⟨_, drawn⟩ _ _ ⟨went, -, words, ys, rfl, k⟩
  rw [List.length_range] at *
  refine hp_bind (hp_wp (gives_exponents.wp fun y st => hp_pure ⟨went, f, ys, drawn, ⟨by simpa [Tabular] using tab, empty, rfl, st, words⟩, fun r m => ?_⟩))
  simpa only [Pairs.table_upto ⟨st.upto.1, st.upto.2.1, fun ρ a => st.upto.2.2 ρ (a.trans m)⟩] using k r m
end Readable.Chain
