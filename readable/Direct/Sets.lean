-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sets are sound. -/
import Prover.Sets
import Direct.Leads
import Direct.Move
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Products Sumcheck
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {trees : List Products.V}
local notation "c" => cardCount
theorem coefs_moved {now : List ℕ} {r left} (h : Moved (now.map fun i => summand.V trees[i]! c) r left) :
    ∀ k < now.length, trees[now[k]!]!.Left left[k]! := fun k hk => by
  have n := h.left.length_eq; rw [List.length_map] at n
  have a := (List.forall₂_iff_get.1 h.left).2 k (by simpa) (by omega)
  simp only [List.get_eq_getElem, List.getElem_map] at a; obtain ⟨a, b, -⟩ := a
  rw [getElem!_pos left k (by omega), getElem!_pos now k hk]
  refine ⟨?_, fun i hi => ((a.weights 3 (by simp [Summand.placed.V, summand.V, stacked])).2 i hi).trans (a.points ▸ (eqAtV_point (fun u v => b.1 _
    (List.mem_flatMap.2 ⟨_, .tail _ (.tail _ (.tail _ (.head _))), v⟩)) i).symm)⟩
  by_cases m : Summand.masked.V (Summand.placed.V (summand.V trees[now[k]]! c) r.length)
  · rw [a.masked m]; simp [Summand.placed.V, summand.V]
  · rw [a.plain m]; simp [Summand.masked.V, Summand.placed.V, summand.V] at m ⊢; omega
theorem mapM_lowered (now : List ℕ) {_ : ∀ i, Decidable (i ∈ now)} (left : List Reduced.V) : (trees.zipIdx.mapM fun q => if q.2 ∈ now then
    StateT.lift (lowered.V q.1 left[now.idxOf q.2]!) else pure q.1 : StateT Oracles.V V _) = pure (lowerAll trees now left) := by
  rw [lowerAll, ← List.mapM_pure]; congr; funext q; split_ifs <;> rfl
variable (leaf : ℕ → Leafage) (fine : ∀ t ∈ trees, t.Fine)
include fine
theorem spec_lowerTrees {now} : Spec (lowerTrees.V trees now) μ o s (allWorth c trees leaf) (fun ts _ => allWorth c ts leaf)
    fun ts _ _ _ => List.Forall₂ V.Like trees ts ∧ ∀ t ∈ ts, t.Fine := fun r h => by
  unfold lowerTrees.V
  simp only [mapM_lowered]
  wp_steps
  rename_i ok; simp only [decide_eq_true_eq, List.all_eq_true] at ok
  refine (Leads.start h _).use (spec_move fun k => trees[now[k]!]!.children (trees[now[k]!]!.own leaf)) fun out μ' _ _ k _ f =>
    wp_pure ⟨μ', k.1, k.2, like_lowerAll fine (coefs_moved f.2.2), (k.congr ?_).3⟩
  unfold valueAll owedAll; linear_combination worth_lowerAll c leaf fine ok.1 ok.2 (coefs_moved f.2.2)
theorem spec_descendTrees : Spec (descendTrees.V trees) μ o s (allWorth c trees leaf) (fun ts _ => allWorth c ts leaf)
    fun ts _ _ _ => List.Forall₂ V.Like trees ts ∧ ∀ t ∈ ts, t.Ended := fun r h => by
  unfold descendTrees.V
  refine wp_then (wp_foldlM (fun _ ts p => ∃ μ', Leads μ o s (o.Holds μ s (r + allWorth c trees leaf)) μ' p.1 p.2 (r + allWorth c ts leaf) ∧
    List.Forall₂ V.Like trees ts ∧ ∀ t ∈ ts, t.Fine) ⟨μ, .start h _, List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩, fine⟩
    fun _ now _ ts ⟨_, _⟩ _ ⟨μ', k, l, f⟩ => ?_) fun ts ⟨_, _⟩ ⟨μ', k, l, f⟩ => ?_
  · exact k.use (spec_lowerTrees leaf f) fun _ μ₂ _ _ k _ g =>
      ⟨μ₂, ⟨k.1, k.2, fun x => (k.3 (by rwa [add_sub_cancel_right])).1⟩, like_trans l g.1, g.2⟩
  wp_steps
  exact ⟨μ', k.1, k.2, ⟨l, fun t m => ⟨of_decide_eq_true (List.all_eq_true.1 ‹_› t m), (f t m).2.2⟩⟩, fun x => ⟨k.3 x, trivial⟩⟩
omit fine
/-- The product of the factors is that of the counts. -/
theorem spec_batchInCounts {bits : SecretV} {differences w e d} (picks : bits.Picks) (stops : bits.Stops [w, 2 ^ e]) (fixed : s.Fixed bits.key) (pos : 0 < d)
    (fits : (differences.map (·.shape[1]!)).sum ≤ 2 ^ e) (factor : ℕ → ℕ → ℕ → F) :
    Spec (batchInCounts.V bits differences w (2 ^ e) (2 ^ d)) μ o s 0 (fun t _ => t.worth c fun card _ j i => -factor i card j)
      (fun t _ _ _ => t.Ended ∧ ∃ on, (whole.V 0 2 (2 ^ d) on).Like t) fun _ _ => ∀ card < c, ∀ j < 2,
        ∏ i ∈ range (2 ^ d), factor i card j = ∏ v ∈ range (2 ^ e), gaps differences v j ^ tally w (bits.at μ 1 [card, ·, v]) := fun r h => by
  unfold batchInCounts.V
  refine wp_bind ((Leads.start h (r + 0)).pass spec_newSheet fun sheet _ _ _ k _ _ => wp_bind (k.pass spec_add fun R _ _ _ k _ hR => ?_))
  wp_steps
  refine k.pass spec_addPool fun _ _ _ _ k _ _ => wp_bind (k.pass spec_commit fun _ μ₁ o₁ s₁ k _ _ => ?_)
  have pR := hR.2.2.1.lin; have pb := picks.lin
  obtain ⟨b, hb⟩ : ∃ b, bits.at μ 1 = b := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, s₁.worth μ₁ + o₁.worth μ₁ + (r + 0) = W := ⟨_, rfl⟩
  let T := bitProducts (2 ^ e) b differences; let P := R.at μ₁ 1
  let leaf (n : ℕ) : Leafage := if n = 0 then fun card _ j i => -factor i card j else bitLeaves w b differences
  unfold coinsByCard.V
  wp_steps
  let A₁ : Values := fun l => 1 - P (l ++ [w]); let A₂ : Values := fun l => stepOperands P T 0 l ^ 2 * T l - P l
  let A₃ : Values := fun l => node (leaf 0 l[0]! 0 l[1]!) d 0 - P (l ++ [0])
  refine wp_coinBox (fun _ : Unit => W) (fun _ => A₁) fun first _ _ _ a₁ => ?_
  wp_steps
  refine wp_coinBox (fun _ : Unit => W + overAll [c, 2] fun l => first l * A₁ l) (fun _ => A₂) fun steps _ _ _ a₂ => ?_
  wp_steps
  refine wp_coinBox (fun _ : Unit => W + overAll [c, 2] (fun l => first l * A₁ l) + overAll [c, 2, w] fun l => steps l * A₂ l) (fun _ => A₃)
    fun last _ _ _ a₃ => ?_
  wp_steps
  refine wp_eqCoins_zero (fun (l : {l // InBox l [c, w]}) v => b (l.1 ++ [v]) ^ 2 - b (l.1 ++ [v])) fun onValue _ _ _ _ _ a₄ => ?_
  wp_steps
  refine wp_coinBox (fun _ : Unit => W + overAll [c, 2] (fun l => first l * A₁ l) + overAll [c, 2, w] (fun l => steps l * A₂ l) +
    overAll [c, 2] fun l => last l * A₃ l) (fun _ l => ∑ v ∈ range (2 ^ e), onValue [v] * (b (l ++ [v]) ^ 2 - b (l ++ [v]))) fun onBit u v _ a₅ => ?_
  obtain ⟨S, B, B'⟩ := (fun h => ⟨_, h, rfl⟩ : ∀ {x y : F}, x = y → ∃ S, x = S ∧ S = y)
    (batched («c» := c) (w := w) (room := 2 ^ e) (R := P) first steps last onValue onBit T (bits.at μ 2) (hb ▸ picks.square) (leaf 0) 0 d)
  have k := k.luck (G' := ∀ card < c, ∀ j < 2, ∏ i ∈ range (2 ^ d), factor i card j = ∏ v ∈ range (2 ^ e), gaps differences v j ^ tally w (b [card, ·, v]))
    (r' := r + 0 + S) fun z => by
      rw [← B, ← add_assoc, hW] at z
      simp only [← add_assoc] at z
      have a₅ := a₅ (fun _ => z) (); have a₃ := a₃ (fun _ => a₅.1) (); have a₂ := a₂ (fun _ => a₃.1) (); have a₁ := a₁ (fun _ => a₂.1) ()
      refine ⟨hW ▸ a₁.1, fun card hc j hj => ?_⟩
      rw [← counts_product (fun card _ k _ => a₄ (fun l => a₅.2 _ l.2) ⟨[card, k], by simp [*]⟩) hc, ← node_neg _ pos,
        ← eq_powers (S := (P [card, j, ·])) (sub_eq_zero.1 (a₁.2 [card, j] (by simp [*]))).symm
          fun k _ => (sub_eq_zero.1 (a₂.2 [card, j, k] (by simp [*]))).symm]
      exact sub_eq_zero.1 (a₃.2 [card, j] (by simp [*]))
  wp_use wp_claim (k.state.at u v) (by linear) fun _ => stops.each; intro _ _ ⟨g₁, _⟩
  wp_use wp_claim g₁.fine (by linear); intro _ _ ⟨g₂, _⟩
  wp_use wp_addKnown g₂.fine; intro _ _ g₃
  wp_use wp_claim g₃.fine (by linear); intro _ _ ⟨g₄, fR⟩
  have k₁ := (((k.gains g₁.at).gains g₂).gains g₃).gains g₄
  wp_steps
  refine k₁.use (spec_move fun _ => stepOperands P T) fun out μ₂ _ _ k l _ => ?_
  wp_use wp_claim k.state (by linear); intro _ _ ⟨g, _⟩
  wp_step
  refine wp_pure (wp_bind ((k.gains g).use (spec_descendTrees leaf (by simp [V.fine_whole])) fun ts μ₃ _ _ k' _ ⟨like, ended⟩ => ?_))
  obtain _ | ⟨t₀, _ | ⟨t₁, _ | _⟩⟩ := like
  simp only [List.forall_mem_cons] at ended
  wp_use wp_claimBits k'.state pb t₁ ended.2.1 fits; intro _ _ g
  refine wp_pure ⟨μ₃, (k'.gains g).1, (k'.gains g).2, ⟨ended.1, _, t₀⟩, fun x => hb ▸ (((k'.gains g).congr ?_).3 x).1.1⟩
  have := owed_step («c» := c) (w := w) (b := b) (R := P) (differences := differences) steps out.left[0]! 1 e
  simp only [k'.later.keeps.at fixed, k₁.later.keeps.at fixed, l.keeps.at fR, hb, valueAll, owedAll, allWorth, t₀.own, t₁.own, V.own_whole,
    List.length_singleton, range_one, sum_singleton, List.getElem!_cons_zero, List.getElem!_cons_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    stepSummand, leaf, P, T, if_true, one_ne_zero, if_false] at B' this ⊢
  linear_combination -B' - this
/-- Each member has its trees. -/
def OnTops (members : List Member) (tops : List Products.V) : Prop :=
  List.Forall₂ (fun q t => ∃ factors first, t = Member.trees.V q.1 q.2 factors first) (members.zipIdx 2) tops
theorem topped (members : List Member) (factors) : OnTops members ((members.zipIdx 2).zipWith (fun q => Member.trees.V q.1 q.2 factors)
    ((members.map fun x => x.rows * x.roots).scanl (· + ·) 0)) := List.forall₂_iff_get.2 ⟨by simp, fun _ _ _ => ⟨_, _, List.getElem_zipWith ..⟩⟩
/-- **Sets**: all entries are listed. -/
theorem spec_batchInSets {members sets} (entry : Entries) (fits : ∀ card, (bagOf members entry card).Fits sets) :
    Spec (batchInSets.V members sets) μ o s 0 (fun q _ => allWorth c q.2 (gapLeaves q.1 entry))
      (fun q _ _ _ => Pointed sets q.1 ∧ OnTops members q.2) fun _ _ => ∀ card < c, bagOf members entry card ⊆ allListed sets := fun r h => by
  unfold batchInSets.V
  extract_lets values room w sizes n
  refine wp_bind ((Leads.start h (r + 0)).pass spec_newSheet fun sheet _ _ _ k _ ⟨_, _, _, m, _⟩ => wp_bind (k.pass spec_add_stops fun bits _ _ _ k l ⟨stops, hb⟩ => ?_))
  refine wp_bind (wp_lift (wp_ghost (wp_bind (k.pass spec_commit fun _ μ₁ o₁ s₁ k _ f => ?_))))
  have fixed : s₁.Fixed bits.key := by rw [hb.2.2.2.2.2.1, ← key_later l m]; exact f.2
  have few : (allListed sets).length ≤ room := allListed_length ▸ Nat.le_pow_clog one_lt_two _
  let count card := repeated (allListed sets) fun v => tally w (bits.at μ₁ 1 [card, ·, v])
  wp_use wp_drawPoints («c» := c) k.state (bagOf members entry) count fun card => ⟨List.forall_mem_append.2 ⟨fits card, fun q m =>
    fits_allListed q (repeated_subset _ _ m)⟩, by
      have := (repeated_length (allListed sets) fun v => (tally_lt w (bits.at μ₁ 1 [card, ·, v])).le).trans (Nat.mul_le_mul_right _ few)
      rw [add_mul, one_mul, add_comm]; exact add_le_add this ((bagOf_length ..).trans (Nat.lt_size_self _).le)⟩
  intro points _ ⟨g, pointed, luck⟩
  refine wp_bind (wp_lift (wp_ghost (wp_then (wp_differences pointed) ?_)))
  rintro differences _ ⟨d, rfl⟩
  obtain ⟨e, d⟩ := d.gaps pointed
  have all : sizes.sum ≤ n := (le_max_left ..).trans (Nat.le_pow_clog one_lt_two _)
  refine wp_bind ((k.gains g).use (spec_batchInCounts hb.2.2.1 stops (g.keeps _ fixed) (Nat.clog_pos one_lt_two (le_max_right _ 2))
    (e ▸ Nat.le_pow_clog one_lt_two _) (roots members (gapLeaves points entry))) fun t μ₂ _ _ k _ ⟨ended, _, like⟩ => ?_)
  wp_use wp_addKnown k.state; intro _ _ g
  refine wp_pure ⟨μ₂, (k.gains g).1, (k.gains g).2, ⟨pointed, topped ..⟩, fun x => (((k.gains g).congr ?_).3 x).imp_right fun p card hc =>
    List.Subset.trans (luck (fun card hc j hj => ?_) card hc) (repeated_subset _ _)⟩
  · rw [worth_roots c _ all like ended]; simp [sizes, add_assoc]
  · rw [← prod_bagOf all, prod_repeated _ _ _ few]; exact (p card hc j hj).trans (prod_congr rfl fun v _ => by rw [d j hj])
end Readable.Direct
