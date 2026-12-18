-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Shares of a client's check, on plain values. -/
import Chain.Said
import Direct.Output
import Direct.Shape
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open KL hiding State
open Direct Model Finset Function
local notation "𝔽" => Direct.F
variable [M : Far] {holder o : Values} {f g : Place → 𝔽} {c s depth turn : ℕ} {a b : ℕ → 𝔽} {w : Vectors} {A : Axes} {η : Place}
theorem heldAt_eq : ∃ u : ℕ → 𝔽, ∀ a, heldAt holder c s a = ∑ part ∈ range parts, u part * a part :=
  ⟨fun part => ∑ r ∈ range clients, if seated[M.slots * c + s]! = parts * r + part then holder [r] else 0, fun _ =>
    sum_comm.trans (by simp only [sum_mul, ite_mul, zero_mul])⟩
theorem heldAt_add : heldAt holder c s (fun i => a i + b i) = heldAt holder c s a + heldAt holder c s b := by
  obtain ⟨u, e⟩ := heldAt_eq (holder := holder) (c := c) (s := s); simp only [e, mul_add, sum_add_distrib]
theorem heldAt_mul (k) : heldAt holder c s (fun i => k * a i) = k * heldAt holder c s a := by
  obtain ⟨u, e⟩ := heldAt_eq (holder := holder) (c := c) (s := s); simp only [e, mul_sum, mul_left_comm]
theorem heldAt_list {α} (l : List α) (a : α → ℕ → 𝔽) : heldAt holder c s (fun i => (l.map (a · i)).sum) = (l.map fun p => heldAt holder c s (a p)).sum := by
  induction l with
  | nil => simp [heldAt]
  | cons p l ih => simp only [List.map_cons, List.sum_cons, heldAt_add, ih]
theorem heldAt_sumOn (a : Place → ℕ → 𝔽) : heldAt holder c s (fun i => sumOn A (a · i) η) = sumOn A (fun ξ => heldAt holder c s (a ξ)) η := by
  obtain ⟨u, e⟩ := heldAt_eq (holder := holder) (c := c) (s := s); simp only [e]
  induction A generalizing η with
  | nil => rfl
  | cons v A ih => simp only [sumOn, mul_sum, ← ih]; exact sum_comm
abbrev inner : List Axes := [[pieceSpan, Model.pos], embeddingLines]
abbrev outer : List Axes := [[Model.card, pieceSpan, Model.pos], embeddingLines]
theorem proper_piece (z : Sizes) : Proper (few :: outer.flatten) ∧ Proper (Model.card :: slot :: position) := by
  have := z.slots; have := z.spans; have := Nat.div_pos (Nat.le_of_dvd z.piece.2.2 z.piece.2.1) (by decide)
  have e : embeddingLines = cutLines (2 ^ 18) 8 4 := z.cards ▸ rfl
  refine ⟨⟨.of_map (·.name) (by simp [e, cutLines, few, pieceSpan, Model.card, cardAxis, Model.pos, Model.lane, axis]), ?_, ?_⟩,
    .of_map (·.name) (by simp [position, slot, Outline.spanAxes, Model.card, cardAxis, Model.pos, axis]), ?_, ?_⟩ <;>
  simp [Bare, e, cutLines, few, pieceSpan, Model.card, cardAxis, Model.pos, Model.lane, axis, position, slot, Outline.spanAxes, Outline.cards,
    Outline.slots, z.cards, *]
  decide +kernel
def weighed (w : Vectors) (A : Axes) (g : Place → 𝔽) : 𝔽 := sumOn A (fun ξ => onAxes w A ξ * g ξ) 0
/-- One part of a piece. -/
theorem piece_eq (z : Sizes) (d : depth ∈ [1, 2]) {rows} : ∑ c ∈ range M.cards, heldAt holder c (turn / steps) (fun part =>
      sumOn [pieceSpan, Model.pos] (weighedPart w outer[0]! outer[1]! f depth) (update 0 Model.card c) - w Model.card c *
        weighedOwn w (inner.take depth) fun is => o (is.modifyHead (positions * part + turn % steps * M.piece + ·))) =
    weighed w (outer.take depth).flatten (lack holder o f turn rows depth) := by
  have n := (List.nodup_cons.1 (proper_piece z).1.1).2; obtain ⟨off, n⟩ : _ ∧ inner.flatten.Nodup := List.nodup_cons.1 n
  have ne : depth ≠ 0 := by simp at d; omega
  have e : (outer.take depth).flatten = Model.card :: (inner.take depth).flatten := by simp at d; obtain rfl | rfl := d <;> rfl
  rw [weighed, e, sumOn]; refine sum_congr rfl fun c _ => ?_
  have u : sumOn [pieceSpan, Model.pos] (weighedPart w outer[0]! outer[1]! f depth) (update 0 Model.card c) =
      w Model.card c * sumOn (inner.headD []) (weighedPart w inner[0]! inner[1]! f depth) (update 0 Model.card c) := by
    rw [← sumOn_smul]; refine sumOn_congr' fun ξ _ k => ?_
    rw [← update_self Model.card c (0 : Place), ← k _ fun m => off (List.mem_append_left _ m)]
    simp at d; obtain rfl | rfl := d <;> exact mul_assoc ..
  simp only [u, weighedPart_eq n (show depth ≤ _ by simp at d ⊢; omega) le_rfl, weighedOwn_eq (take_nodup n) (update 0 Model.card c), ← sumOn_smul,
    ← sumOn_sub, heldAt_sumOn, if_neg ne, lack]
  refine sumOn_congr' fun ξ _ k => ?_
  simp only [← heldAt_mul, onAxes, List.map_cons, List.prod_cons, k _ fun m => off ((List.take_sublist ..).flatten.subset m), update_self,
    mul_sub, mul_assoc]
  simp at d; obtain rfl | rfl := d <;> rfl
omit M in
theorem weighed_zero (p : Proper (few :: A)) (r : ReadsOnly g (· ∈ few :: A)) (h : ∀ w, weighed w A g = 0) (u : InRange η) : g η = 0 := by
  rw [← h _, weighed, sumOn_pick (List.nodup_cons.1 p.1).2 fun a m => u a (p.2.2 a (.tail _ m))]
  refine r _ _ fun a m => ?_; split; · rfl
  rw [(List.mem_cons.1 m).resolve_right ‹_›]; exact Nat.lt_one_iff.1 (u _ one_pos)
omit M in
theorem zero_of_coins {α} {l : List α} {v : α → 𝔽} (h : ∀ k : ℕ → 𝔽, (l.zipIdx.map fun p => k p.2 * v p.1).sum = 0) : ∀ p ∈ l, v p = 0 := by
  induction l using List.reverseRecOn with
  | nil => nofun
  | append_singleton l a ih =>
    simp only [List.zipIdx_append, List.map_append, List.sum_append, List.zipIdx_singleton, List.map_singleton, List.sum_singleton, zero_add] at h
    have old := ih fun k => by
      rw [← h (update k l.length 0), update_self, zero_mul, add_zero]
      exact congrArg _ (List.map_congr_left fun p m => by rw [update_of_ne (by have := List.snd_lt_add_of_mem_zipIdx m; omega)])
    refine List.forall_mem_append.2 ⟨old, List.forall_mem_singleton.2 ?_⟩
    simpa [List.map_congr_left fun p m => old p.1 (List.fst_mem_of_mem_zipIdx (k := 0) m)] using h 1
variable [Setting] {Q : Seating.V} {y : Output.V}
omit M in
/-- Luck for any values that are linear in the coins on parts, and affine in each vector. -/
theorem wp_drawn [Outline] [Judge] {all : List Holder} {t : State} (c : Catches all (requests.V Q * (42 + verdicts))) (n : Proper y.groups.flatten)
    (g : Holder → String × ℕ × Tensor.V → Place → 𝔽) (m : Holder → 𝔽) :
    wp (Output.draw.V Q y) t fun k t' => (∃ u o, t' = t.at u o) ∧ k.1.size = y.parts.length ∧ ∃ w, Drew y k.2 w ∧ ∀ h ∈ all,
      m h = (y.parts.zipIdx.map fun p => k.1 p.2 * weighed w (y.groups.take p.1.2.1).flatten (g h p.1)).sum →
      m h = 0 ∧ ∀ p ∈ y.parts, ∀ w, weighed w (y.groups.take p.2.1).flatten (g h p) = 0 := by
  let gap h (k : ℕ → 𝔽) w := (y.parts.zipIdx.map fun p => k p.2 * weighed w (y.groups.take p.1.2.1).flatten (g h p.1)).sum + -m h
  unfold Output.draw.V; wp_steps
  refine wp_mono (c _ _ (fun h w k => gap h k w) fun h w => (Affine.list fun q m =>
    (Affine.entry (by simpa using List.snd_lt_add_of_mem_zipIdx m)).mul _).add (.const _)) ?_
  rintro k _ ⟨⟨u, o, rfl⟩, size, luck⟩
  wp_use wp_groups c (P := fun h => gap h k) (T := fun h => ∀ w k, gap h k w = 0) n.1 (fun h w a m => ?_) fun h m z => luck h m z
  · refine (Affine.list fun q _ => ?_).add (.const _); simp only [mul_comm (k _)]
    exact (Affine.sumOn (fun ζ s => (Affine.onAxes (take_nodup n.1) (s a (n.2.2 a m))).mul _) _ .zero).mul _
  rintro ks _ ⟨⟨u, o, rfl⟩, w, d, caught⟩
  refine wp_pure ⟨⟨u, o, rfl⟩, size, w, d, fun h v z => ?_⟩
  have all := caught h v fun w' e => by
    simp only [gap, weighed, onAxes_congr fun a m => e a ((List.take_sublist ..).flatten.subset m)]; exact add_neg_eq_zero.2 z.symm
  have zero : m h = 0 := by simpa [gap] using all w 0
  exact ⟨zero, fun p u w => zero_of_coins (v := fun p => weighed w (y.groups.take p.2.1).flatten (g h p)) (fun k => by simpa only [gap, zero, neg_zero, add_zero] using all w k) p u⟩
end Readable.Chain
