-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover of sets passes, and hides. -/
import Direct.HonestLed
import Direct.Sets
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL Finset Products Sumcheck
attribute [local irreducible] prime
variable [Setting] {A : Aim} {o o₁ : Oracles.V} {s s₁ : State} {L L₁ : Ledger} {t : Hid → Meanings → F} {trees : List Products.V}
local notation "c" => cardCount
theorem operand_operands (m : Mind) (vs n i) : (m.operands vs).operand n i = vs n i := by simp [Mind.operand, Mind.operands]
theorem get_operands {m : Mind} {vs n} (h : n ≠ "operand") : (m.operands vs).get n = m.get n := Function.update_of_ne h ..
theorem leaves_after {o₂ s₂ L₂} (a : o₁.After s₁ L₁ o₂ s₂ L₂) : L₂.mind.leaves = L₁.mind.leaves := by
  unfold Mind.leaves; rw [a.registers _ (by decide)]
/-- A move, behind the step that names its operands. -/
theorem Led.move (k : Led o s L o₁ s₁ L₁ t) {ss vs Q} (settled : L₁.Settled fun h n i => vs n i h) (g : ∀ out o₂ s₂ L₂,
    Led o s L o₂ s₂ L₂ (fun h μ => t h μ - valueAll ss (vs · · h) + owedAll ss (vs · · h) out.left) → o₁.After s₁ L₁ o₂ s₂ L₂ →
    Moved ss out.point out.left → Q out (o₂, s₂) L₂) : hp A (move.V ss none false 1) (o₁, s₁) (L₁.think (·.operands vs)) Q := by
  have a := (sure_keeps k.sure (f := (·.operands vs)) fun _ _ => get_operands).2.1
  refine (k.think fun n m => get_operands (by simp_all)).use (serves_move fun h h' e n _ i _ l _ => ?_) fun out _ _ _ k b f =>
    g out _ _ _ (by simp only [Ledger.think, operand_operands] at k; exact k) (after_trans a b) f.2.2.2
  simp only [Ledger.think, operand_operands]
  exact congrFun (congrFun₂ (settled h h' (a.le.same _ _ e)) n i) l
theorem serves_descendTrees (fine : ∀ t ∈ trees, t.Fine) (settled : L.Settled L.mind.leaves) :
    Serves A (descendTrees.V trees) o s L (fun h _ => allWorth c trees (L.mind.leaves h)) (fun ts h _ => allWorth c ts (L.mind.leaves h))
      fun ts _ _ _ => List.Forall₂ V.Like trees ts ∧ ∀ t ∈ ts, t.Ended := fun sure => by
  let _ := A.judge
  unfold descendTrees.V
  refine hp_then (hp_foldlM (fun _ ts p L' => Led o s L p.1 p.2 L' (fun h _ => allWorth c ts (L.mind.leaves h) - allWorth c trees (L.mind.leaves h)) ∧
    o.After s L p.1 p.2 L' ∧ List.Forall₂ V.Like trees ts ∧ ∀ t ∈ ts, t.Fine) ⟨(Led.start sure).congr fun _ _ _ _ _ => sub_self _, after_refl.1,
    List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, fine⟩ ?_) ?_
  · rintro _ now _ ts ⟨o₁, s₁⟩ L₁ - ⟨k, a, like, fine⟩
    unfold lowerTrees.V
    simp only [mapM_lowered]
    hp_step
    rename_i ok; simp only [decide_eq_true_eq, List.all_eq_true] at ok
    refine k.move (vs := fun n half h => (now.map (ts[·]!))[n]!.children ((now.map (ts[·]!))[n]!.own (L₁.mind.leaves h)) half)
      (fun h h' e => by simp only [leaves_after a, settled.mono a.le h h' e])
      fun out _ _ _ k b moved => ?_
    refine hp_pure ⟨k.congr fun h _ _ _ _ => ?_, after_trans a b, (like_lowerAll fine (coefs_moved moved)).imp_left (like_trans like)⟩
    have e n (m : n ∈ range now.length) : (now.map (ts[·]!))[n]! = ts[now[n]!]! := by simp [mem_range.1 m]
    have := worth_lowerAll c (L.mind.leaves h) fine ok.1 ok.2 (coefs_moved moved)
    simp +contextual only [valueAll, owedAll, List.length_map, leaves_after a, e] at this ⊢
    linear_combination this
  · rintro ts ⟨o₁, s₁⟩ L₁ ⟨k, a, like, f⟩
    hp_step
    exact ⟨k.sure, a, k.frame, ⟨like, fun t m => ⟨of_decide_eq_true (List.all_eq_true.1 ‹List.all _ _ = true› t m), (f t m).2.2⟩⟩, fun h D μ u v r z => by
      have := k.holds h D μ u v _ z; rwa [add_assoc, add_sub_cancel] at this⟩
theorem leaves_grow (m : Mind) (y) : (m.grow y).leaves = y := by funext h n _ _ _ _; simp [Mind.leaves, Mind.grow]
theorem get_grow {m : Mind} {y n} (h : n ≠ "leaves") : (m.grow y).get n = m.get n := Function.update_of_ne h ..
theorem lasting {n} (h : n ∉ "operand" :: scratchNames) : n ≠ "leaves" ∧ n ≠ "counts" ∧ n ≠ "products" := by simp_all [scratchNames]
theorem wp_coinArray_all [Judge] {shape apart Q} (h : ∀ W u v, Q W (s.at u v)) : wp (coinArray.V shape apart) s Q :=
  wp_bind (wp_coins_all fun _ _ _ _ _ => wp_pure (h _ _ _))
theorem wp_eqCoins_any [Judge] {n least Q} (h : ∀ W u v, Q W (s.at u v)) : wp (eqCoins.V n least) s Q :=
  wp_ite (fun _ => wp_bind (wp_coinArray_all fun _ _ _ => wp_pure (h _ _ _))) fun _ => wp_then
    (wp_mapM_each (fun s' => ∃ u v, s' = s.at u v) (fun _ _ => True) ⟨_, _, rfl⟩ (by
      rintro _ - _ ⟨_, _, rfl⟩; exact wp_coins_all fun _ _ _ _ _ => ⟨trivial, _, _, rfl⟩)) (by
      rintro _ _ ⟨-, _, _, rfl⟩; exact wp_bind (wp_eqArray_if fun _ _ _ => wp_pure (h _ _ _)))
theorem Led.batchInCounts (k : Led o s L o₁ s₁ L₁ t) {bits : SecretV} {differences w e d b leaf} (hb : L₁.mind.get "counts" 0 = b) (hl : L₁.mind.leaves = leaf)
    (picks : bits.Picks) (stops : bits.Stops [w, 2 ^ e]) (shape : bits.shape = [c, w, 2 ^ e]) (has : L₁.Has bits b) (settled : L₁.Settled b ∧ L₁.Settled leaf)
    (fits : (differences.map (·.shape[1]!)).sum ≤ 2 ^ e) (right : ∀ h, L₁.good h → AreBits c w (2 ^ e) (b h) ∧ ∀ card < c, ∀ j < 2,
      node (leaf h 0 card 0 j) d 0 = ∏ v ∈ range (2 ^ e), gaps differences v j ^ tally w (b h [card, ·, v])) :
    hp A (batchInCounts.V bits differences w (2 ^ e) (2 ^ d)) (o₁, s₁) L₁ fun T p L₂ => Led o s L p.1 p.2 L₂ (fun h μ => t h μ + T.worth c (leaf h 0)) ∧
      (T.Ended ∧ ∃ on, (whole.V 0 2 (2 ^ d) on).Like T) ∧ L₁ ≤ L₂ ∧ L₂.mind.leaves = fun h => Function.update (leaf h) 1 (bitLeaves w (b h) differences) := by
  let T h := bitProducts (2 ^ e) (b h) differences; let P h := powersOf w (T h)
  let y h := Function.update (leaf h) 1 (bitLeaves w (b h) differences)
  let _ := A.judge
  unfold batchInCounts.V
  refine k.filled (f := fun u => (u.grow y).set "products" 0 T) (v := P)
    (fun n m => (Mind.get_set_ne (lasting m).2.2).trans (get_grow (lasting m).1)) (fun h h' e => by simp only [P, T, settled.1 h h' e])
    fun sheet R o₂ s₂ k hR pR _ sR => ?_
  hp_step
  rw [show L₁.think _ = L₁.think fun u => ((u.grow y).set "products" 0 T).fill R P by subst hb hl; rfl]
  generalize e₂ : L₁.think _ = L₂ at k hR
  have le : L₁ ≤ L₂ := e₂ ▸ Ledger.le_think _
  have back h D μ (u : L₂.Allows h D μ) : L₁.Allows h D μ := by
    have w {a l} := Mind.wrote_write (m := (L₁.mind.grow y).set "products" 0 T) (v := fun h l => P h (Classical.epsilon (R.reads · l))) (key := R.key)
      (places := fun l => ∃ i, R.reads i l) (k := a) (l := l)
    subst e₂; exact { u with secret := fun a l m => (u.secret a l (w m).1).trans ((w m).2 h) }
  have e₃ : L₂.mind.leaves = y ∧ L₂.mind.get "products" 0 = T := by
    subst e₂; exact ⟨leaves_grow L₁.mind y, rfl⟩
  refine k.pass serves_addPool fun _ _ _ _ k a₁ _ => hp_bind (k.pass serves_commit fun _ o₃ s₃ L₃ k a₂ _ => ?_)
  have a := after_trans a₁ a₂; have lR := pR.lin; have lb := picks.lin
  unfold coinsByCard.V
  iterate 3 hp_step; refine hp_wp (wp_coinArray_all fun _ _ _ => ?_)
  hp_step; refine hp_wp (wp_eqCoins_any fun onValue _ _ => ?_)
  hp_step; refine hp_wp (wp_coinArray_all fun onBit u v => ?_)
  rename_i first _ _ steps _ _ last _ _ _ _
  hp_sure wp_claim (k.state.at u v) (by linear) fun _ => stops.each; intro _ _ ⟨g₁, _⟩
  hp_sure wp_claim g₁.fine (by linear); intro _ _ ⟨g₂, _⟩
  hp_sure wp_addKnown g₂.fine; intro _ _ g₃
  hp_sure wp_claim g₃.fine (by linear); intro _ _ ⟨g₄, _⟩
  have k := (((k.gains g₁.at).gains g₂).gains g₃).gains g₄
  hp_step
  rw [show L₃.think _ = L₃.think (·.operands fun _ i h => stepOperands (P h) (T h) i) by
    simp only [Ledger.think, Mind.steps, a.registers "products" (by decide), e₃.2, P]]
  refine k.move (fun h h' e => by simp only [P, T, settled.1.mono (le.trans a.le) h h' e]) fun out _ _ L₄ k a₃ _ => ?_
  hp_sure wp_claim k.state (by linear); intro _ _ ⟨g, _⟩
  have e₄ : L₄.mind.leaves = y := (leaves_after a₃).trans ((leaves_after a).trans e₃.1)
  refine hp_bind (hp_lift (hp_pure (hp_bind ((k.gains g).use (serves_descendTrees (by simp [V.fine_whole])
    (e₄ ▸ (show L₁.Settled y from fun h h' e => by simp only [y, settled.1 h h' e, settled.2 h h' e]).mono (le.trans (a.le.trans a₃.le)))) fun ts _ _ L₅ k a₄ ⟨like, ended⟩ => ?_))))
  obtain _ | ⟨t₀, _ | ⟨t₁, _ | _⟩⟩ := like
  simp only [List.forall_mem_cons] at ended
  hp_sure wp_claimBits k.state lb t₁ ended.2.1 fits; intro _ _ g
  refine hp_pure ⟨(k.gains g).congr fun h D μ p q => ?_, ⟨ended.1, _, t₀⟩, le.trans (a.le.trans (a₃.le.trans a₄.le)), (leaves_after a₄).trans e₄⟩
  have p := (a.allows _ _ _ (a₃.allows _ _ _ (a₄.allows _ _ _ p).1).1).1
  obtain ⟨bit, root⟩ := right h (le.good _ (a.le.good _ (a₃.le.good _ (a₄.le.good _ q))))
  have B card (x : card < c) k (y : k < w) v (z : v < 2 ^ e) : bits.at μ 1 [card, k, v] = b h [card, k, v] := has h D μ (back _ _ _ p) _ (by simp [*])
  have C card (x : card < c) j (y : j < 2) k (z : k < w + 1) : R.at μ 1 [card, j, k] = P h [card, j, k] := hR h D μ p _ (by simp [*])
  have all := batched («c» := c) (w := w) (room := 2 ^ e) (b := b h) (R := P h) first steps last onValue.1 onBit (T h) _ (fun _ => rfl) (leaf h 0) 0 d
  have zero {ns} {f g : Values} (z : ∀ l, InBox l ns → g l = 0) : overAll ns (fun l => f l * g l) = 0 :=
    (overAll_congr fun l m => by rw [z l m, mul_zero]).trans (overAll_zero _)
  rw [zero, zero, zero, zero] at all; rotate_left
  · rintro _ (_ | ⟨x, _ | ⟨y, _ | _⟩⟩); exact sum_eq_zero fun v m => mul_eq_zero_of_right _ (bit _ x _ y v (mem_range.1 m))
  · rintro _ (_ | ⟨x, _ | ⟨y, _ | _⟩⟩); exact sub_eq_zero.2 ((root _ x _ y).trans (counts_product bit x _).symm)
  · rintro _ (_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩); exact sub_eq_zero.2 (powers_step (T h [_, _, ·]) z).symm
  · rintro _ (_ | ⟨x, _ | ⟨y, _ | _⟩⟩); exact sub_eq_zero.2 (powers_top w (T h [_, _, ·])).symm
  have owed := owed_step («c» := c) (w := w) (b := b h) (R := P h) (differences := differences) steps out.left[0]! 1 e
  have own (u : Products.V) (n) (e : u.name = n ∧ u.first = 0) : u.own (y h) = y h n := by funext _ _; simp only [V.own, e, zero_add]
  rename_i T₀ _ T₁ _ _ _ _
  have W : T₁.worth c (bitLeaves w (bits.at μ) differences) = T₁.worth c (bitLeaves w (b h) differences) := by
    simp only [ended.2.1.worth, t₁.2.1, t₁.2.2.1, whole.V, bitLeaves]
    refine sum_congr rfl fun _ x => sum_congr rfl fun _ _ => sum_congr rfl fun _ y => sum_congr rfl fun _ z => ?_
    rw [mem_range] at x y z; rw [B _ x _ (Nat.mod_lt _ (by omega)) _ z]
  have C₀ card x j y := C card (mem_range.1 x) j (mem_range.1 y)
  have C₁ card x j y k z := C₀ card x j y k (Nat.lt_succ_of_lt (mem_range.1 z))
  have C₂ card x j y k (z : k ∈ range w) := C₀ card x j y (1 + k) (by have := mem_range.1 z; omega)
  have B card x k y v z := B card (mem_range.1 x) k (mem_range.1 y) v (mem_range.1 z)
  simp +contextual only [Pi.add_apply, Pi.sub_apply, e₄, allWorth, valueAll, owedAll, List.length_singleton, range_one, sum_singleton, List.getElem!_cons_zero,
    List.getElem!_cons_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, own _ 0 (t₀.2.2.2.2.imp_right (·.1)), own _ 1 (t₁.2.2.2.2.imp_right (·.1)), own (whole.V _ _ _ _) _ ⟨rfl, rfl⟩,
    picks.square, B, C₀ _ _ _ _ _ w.lt_succ_self, C₀ _ _ _ _ _ w.succ_pos, C₁, C₂, W, stepSummand, T, cardCount] at all owed ⊢
  simp only [whole.V, y, Function.update_self, Function.update_of_ne zero_ne_one] at all owed ⊢
  linear_combination -all - owed
/-- **Sets**, for entries that are listed. -/
theorem Led.batchInSets (k : Led o s L o₁ s₁ L₁ t) {members sets entry} (he : L₁.mind.entries sets = entry) (settled : L₁.Settled entry)
    (right : sets.length ≤ 1024 → ∀ h, L₁.good h → ∀ card < c, bagOf members (entry h) card ⊆ allListed sets) :
    hp A (batchInSets.V members sets) (o₁, s₁) L₁ fun q p L₂ => Led o s L p.1 p.2 L₂ (fun h μ => t h μ + allWorth c q.2 (gapLeaves q.1 (entry h))) ∧
      (sets.length ≤ 1024 ∧ Pointed sets q.1 ∧ OnTops members q.2) ∧ L₂.Settled L₂.mind.leaves ∧
      ∀ h, ∀ n ≥ 2, L₂.mind.leaves h n = gapLeaves q.1 (entry h) n := by
  let _ := A.judge
  let b h := countBits sets (bagOf members (entry h))
  have sb : L₁.Settled b := fun h h' e => by simp only [b, settled h h' e]
  unfold batchInSets.V
  extract_lets values room w sizes n
  refine k.filled (f := (·.set "counts" 0 b)) (v := b) (fun n m => Mind.get_set_ne (lasting m).2.1) sb
    fun sheet bits o₂ s₂ k has picks stops shape => ?_
  refine hp_bind (hp_lift (hp_ghost ?_))
  rw [show L₁.think _ = L₁.think fun u => (u.set "counts" 0 b).fill bits b by simp only [Ledger.think, Mind.counts, he, b]]
  refine hp_bind (k.pass serves_commit fun _ o₃ s₃ L₃ k a _ => ?_)
  have le : L₁ ≤ L₃ := (Ledger.le_think _).trans a.le
  have few : (allListed sets).length ≤ room := allListed_length ▸ Nat.le_pow_clog one_lt_two _
  by_cases short : sets.length ≤ 1024; swap
  · exact hp_bind (hp_lift (hp_bind (hp_wp (wp_require fun x => absurd (of_decide_eq_true x) short))))
  hp_sure wp_drawPoints_all k.state; intro points _ ⟨g, pointed⟩
  refine hp_bind (hp_lift (hp_ghost (hp_bind (hp_of (wp_differences pointed) ?_))))
  rintro differences _ ⟨d, rfl⟩
  obtain ⟨e, d⟩ := d.gaps pointed
  have all : sizes.sum ≤ n := (le_max_left ..).trans (Nat.le_pow_clog one_lt_two _)
  let y h := Function.update (gapLeaves points (entry h)) 0 fun card _ j i => -roots members (gapLeaves points (entry h)) i card j
  rw [show L₃.think _ = L₃.think (·.grow y) by
    subst he; simp only [Ledger.think, Mind.gapped, y]; unfold Mind.entries; rw [a.registers "entries" (by decide)]; rfl]
  have le' := le.trans (Ledger.le_think (·.grow y))
  refine hp_then (((k.gains g).think fun n m => get_grow (lasting m).1).batchInCounts (b := b) (congrFun (a.registers "counts" (by decide)) 0)
    (leaves_grow _ y) picks stops shape (fun h D μ u => has.after a h D μ { u with }) ⟨sb.mono le', fun h h' e => by simp only [y, settled.mono le' h h' e]⟩
    (e ▸ Nat.le_pow_clog one_lt_two _) fun h v => ⟨fun _ _ _ _ _ _ => by simp only [b, countBits]; split <;> simp, fun card x j z => ?_⟩) ?_
  · have sub := right short h (le'.good h v) card x
    refine (node_neg _ (Nat.clog_pos one_lt_two (by omega))).trans ((prod_bagOf all ..).trans ((prod_occurs sub _ few).trans (prod_congr rfl fun v _ => ?_)))
    rw [d j z]; congr 1
    exact (tally_bits (List.count_le_length.trans_lt (by rw [List.length_map]; exact (bagOf_length ..).trans_lt (Nat.lt_size_self _)))).symm
  rintro T ⟨_, _⟩ L₄ ⟨k, ⟨ended, _, like⟩, le₄, e₄⟩
  hp_sure wp_addKnown k.state; intro _ _ g
  refine hp_pure ⟨(k.gains g).congr fun h _ _ _ _ => ?_, ⟨short, pointed, topped ..⟩, fun h h' e => by
    simp only [e₄, y, b, settled.mono (le'.trans le₄) h h' e], fun h n m => ?_⟩
  · simp only [y, Function.update_self]; rw [worth_roots c _ all like ended]; dsimp only [sizes, n, cardCount, Pi.zero_apply]; ring
  · simp only [e₄, y]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
end Readable.Direct
